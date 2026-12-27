"""Build the reader's graph from the Lean kernel data and the short proof sketches.

Run after 'lake build BeyondBox' with both subdirectories of the repository in place.
"""
from pathlib import Path
import argparse
import base64
import gzip
import hashlib
import json
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BOX = HERE.parents[1] / "box-congruences-and-moments"
sys.path.insert(0, str(BOX / "guide"))
import extract as box  # the Box reader and this one use the same dependency traversal

P = BOX / "lean"
CACHE = P / ".lake" / "beyond-guide"
INDEX = CACHE / "decls.json"
LABELS = {
    "lean": "Lean proof",
    "conditional": "Conditional proof",
    "ref": "Research input",
    "model": "Data to supply",
    "gap": "Unfinished step",
    "limit": "Open scope",
}
REPO = "https://github.com/pissedmf/box-congruences-and-reciprocal-moments"
PROJECT = "beyond-box-congruences"


def collect():
    result = {}
    todo = ["BeyondBox", "BoxMoments"]
    while todo:
        name = todo.pop()
        if name in result:
            continue
        f = P / (name.replace(".", "/") + ".lean")
        result[name] = f
        for s in re.findall(r"(?m)^(?:public )?import (?:all )?((?:BeyondBox|BoxMoments)(?:\.[\w.]+)*)\s*$",
                            f.read_text(encoding="utf-8")):
            if s not in result:
                todo.append(s)
    return result


def digest(files):
    h = hashlib.sha256()
    for name, f in sorted(files.items()):
        h.update(name.encode() + b"\0" + hashlib.sha256(f.read_bytes()).digest())
    return h.hexdigest()


def source_graph(text, files):
    """Check all versions of compiler-generated equations across imports.

    Separate imports may generate the same equation lemma with different
    private case splitters. Require identical named dependencies after
    contracting the private helpers, for every version of every such lemma.
    """
    rows, alternatives = {}, []
    for line in text.splitlines():
        if not line.startswith("ROW|"):
            continue
        _, _, name, k, pos, _, typ, body = line.split("|")
        if name not in rows:
            rows[name] = line
            continue
        old = rows[name].split("|")
        if k != "t" or old[3] != k or pos != "0" or old[4] != pos or old[6] != typ:
            raise ValueError("Unexpected duplicate declaration " + name)
        if old[7] != body:
            alternatives.append((name, line))
    graph = box.extract("\n".join(rows.values()), files)
    for name, alt in alternatives:
        prev, rows[name] = rows[name], alt
        variant = box.extract("\n".join(rows.values()), files)
        rows[name] = prev
        if variant != graph:
            raise ValueError("Generated equation changes source dependencies " + name)
    return graph


def export(files):
    """Read project references in both types and bodies using import all."""
    CACHE.mkdir(parents=True, exist_ok=True)
    query = "module\nimport Lean.Util.FoldConsts\nimport Lean.DeclarationRange\n"
    query += "".join("import all " + n + "\n" for n in sorted(files))
    spec = " || ".join("(\x60" + n + ").isPrefixOf n" for n in ("BeyondBox", "BoxMoments"))
    with TemporaryDirectory(dir=CACHE) as tmp:
        src = Path(tmp) / "BeyondGuide.lean"
        src.write_text(query + box.EXPORT.replace("@@PREFIX@@", spec), encoding="utf-8")
        text = box.lean(P, src)
    found = set(re.findall(r"(?m)^MODULE (\S+)$", text))
    if set(files) != found:
        raise SystemExit(f"Unexpected set of modules {found ^ set(files)}")
    result = source_graph(text, files)
    rows = result["decls"]
    keep = {i for i, r in enumerate(rows) if result["modules"][r[1]][1].startswith("BeyondBox.")}
    todo = list(keep)
    while todo:
        row = rows[todo.pop()]
        for j in row[4] + row[5]:
            if j not in keep:
                keep.add(j)
                todo.append(j)
    remap = {old: new for new, old in enumerate(sorted(keep))}
    result["decls"] = [
        [*r[:4], [remap[j] for j in r[4]], [remap[j] for j in r[5]]]
        for i, r in enumerate(rows) if i in keep
    ]
    result["fingerprint"] = digest(files)
    INDEX.write_text(box.encode(result) + "\n", encoding="utf-8")
    print(len(files), "source files,", len(keep), "named declarations",
          sum(r[3] == "t" for r in result["decls"]), "proofs")
    return result


def validate(data, nodes, files):
    if data["fingerprint"] != digest(files):
        raise SystemExit("Rebuild the index from these Lean sources first.")
    rows = data["decls"]
    lookup = {r[0]: i for i, r in enumerate(rows)}
    assert len(rows) == len(lookup)
    text = {m: f.read_text(encoding="utf-8").splitlines() for m, f in files.items()}
    for i, (name, mod, line, kind, typ, body) in enumerate(rows):
        path, key = data["modules"][mod]
        assert path == 0 and line > 0 and kind in ("t", "d", "i", "o")
        assert name.split(".")[-1] in text[key][line-1], name
        assert all(0 <= v < len(rows) and v != i for v in typ + body), name
    by_id = {n["id"]: n for n in nodes}
    assert len(nodes) == len(by_id)
    entered, finished = set(), set()

    def check(k):
        if k in finished:
            return
        assert k in by_id and k not in entered, k
        entered.add(k)
        n = by_id[k]
        assert re.fullmatch("[a-z0-9-]+", k)
        assert n["status"] in LABELS and len(n["detail"]) > 40
        assert len(set(n["deps"])) == len(n["deps"])
        if "url" in n:
            assert n["url"].startswith("https://")
        if n["status"] == "ref":
            assert "url" in n
        n["ids"] = [lookup[a] for a in n["lean"]]
        if n["status"] in ("lean", "conditional"):
            assert any(rows[v][3] == "t" for v in n["ids"]), k
        for dep in n["deps"]:
            check(dep)
        entered.remove(k)
        finished.add(k)

    for k in by_id:
        check(k)


STATEMENTS = CACHE / "statements.json"
QUERY = r"""module
import Lean
import all BeyondBox
set_option pp.funBinderTypes true
set_option pp.proofs false
set_option pp.maxSteps 200000
set_option pp.deepTerms true
set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let names : Array Name := #[
@@NAMES@@]
  for n in names do
    let value ← getConstInfo n
    let ty ← liftTermElabM do
      let ty ← Meta.ppExpr value.type
      return ty.pretty 90
    let extra ← liftTermElabM do
      if let some info := getStructureInfo? (← getEnv) n then
        let mut parts := #[]
        for i in [:info.fieldNames.size] do
          if let some p := info.getProjFn? i then
            let c ← getConstInfo p
            let t ← Meta.ppExpr c.type
            parts := parts.push (info.fieldNames[i]!.toString ++ " : " ++ t.pretty 90)
        return String.intercalate "\n\n" parts.toList
      if let .defnInfo x := value then
        if ty.endsWith "Prop" then
          return (← Meta.ppExpr x.value).pretty 90
      return ""
    let deps ← collectAxioms n
    let row := toJson #[n.toString, ty, String.intercalate " " (deps.toList.map Name.toString), extra]
    logInfo m!"STATEMENT {row.compress}"
"""


def statements(nodes, fingerprint, cached):
    """Print selected types and their transitive axiom dependencies in the pinned Lean."""
    names = sorted({name for n in nodes for name in n["lean"]})
    assert all(re.fullmatch(r"[.\w']+", s) for s in names)
    key = hashlib.sha256((QUERY + fingerprint).encode()).hexdigest()
    saved = {}
    if cached and STATEMENTS.is_file():
        data = json.loads(STATEMENTS.read_text(encoding="utf-8"))
        if data["fingerprint"] == key:
            saved = data["items"]
    missing = [n for n in names if n not in saved]
    if missing:
        expr = ",\n".join("    `" + n for n in missing)
        with TemporaryDirectory(dir=CACHE) as td:
            src = Path(td) / "Statements.lean"
            src.write_text(QUERY.replace("@@NAMES@@", expr), encoding="utf-8")
            output = box.lean(P, src)
        for line in output.splitlines():
            if line.startswith("STATEMENT "):
                name, typ, axs, extra = json.loads(line.removeprefix("STATEMENT "))
                assert name in missing and name not in saved
                deps = sorted(axs.split())
                assert set(deps) <= {"Classical.choice", "propext", "Quot.sound"}
                saved[name] = [typ, deps, extra]
        if set(missing).difference(saved):
            raise SystemExit(f"Missing statements {set(missing).difference(saved)}")
        cache = {"fingerprint": key, "items": saved}
        STATEMENTS.write_text(box.encode(cache) + "\n", encoding="utf-8")
    return {k: saved[k] for k in names}


def locate(data, nodes):
    """Link to the passage that presents this result, using the compiled names where possible."""
    root = HERE.parent / "paper"
    book = (root / "BeyondBoxCongruences.tex").read_text(encoding="utf-8")
    sections = re.findall(r"\\input\{(sections/[a-z0-9-]+)\}", book)
    content = {"BeyondBoxCongruences": book.splitlines()}
    lines = {}
    for stem in sections + ["BeyondBoxCongruences"]:
        if stem not in content:
            content[stem] = (root / (stem + ".tex")).read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(content[stem], 1):
            for mod, row in re.findall(r"\\leanref\{([\w/]+)\}\{(\d+)\}", line):
                lines.setdefault((mod.replace("/", "."), int(row)), [stem, i])
    for n in nodes:
        if "passage" in n:
            tag = n["passage"]
            if isinstance(tag, str):
                matches = [i for i, s in enumerate(content["BeyondBoxCongruences"], 1) if tag in s]
                assert len(matches) == 1, (tag, matches)
                n["paper"] = ["BeyondBoxCongruences", matches[0]]
            else:
                stem, number = tag
                path = "sections/" + stem
                assert path in content and 1 <= number <= len(content[path])
                assert content[path][number - 1].strip(), tag
                n["paper"] = [path, number]
        else:
            for j in n["ids"]:
                _, m, row, *_ = data["decls"][j]
                pair = (data["modules"][m][1], row)
                if pair in lines:
                    n["paper"] = lines[pair]
                    break
        assert "paper" in n, n["id"]


def render(data, home):
    """The two proof guides share an offline reader and navigation conventions."""
    page = (BOX / "guide" / "viewer.in").read_text(encoding="utf-8")
    for a, b in [
        ("Box congruences and reciprocal moments", "Beyond Box Congruences"),
        ("const site = 'box-congruences-and-moments/';", "const site = 'beyond-box-congruences/';"),
        ("site+'paper/BoxCongruences.pdf'", "site+'paper/BeyondBoxCongruences.pdf'"),
        ("site+'PROOF_MAP.md'", "site+'guide/README.md'"),
        ("site+'paper/sections/'+n.paper[0]", "site+'paper/'+n.paper[0]"),
        ("Published reference ↗", "Research reference ↗"),
        ("Published inputs", "Research inputs"),
        ("The paper view is a curated proof sketch.",
         "The paper view is a curated proof sketch. Open Lean type and axioms to see the"
         " printed hypotheses. For input records, expand Definition or field types."
         " Lean may abbreviate proof arguments with ⋯."),
        (page[page.index("const guideList ="):page.index("const words=")], "const guideList = D.nodes;\n"),
        ("['ref','model','gap']", "['ref','model','gap','limit']"),
        ("const gaps=deps.filter(k=>byId.get(k).status==='gap');",
         "const gaps=deps.filter(k=>['limit','gap'].includes(byId.get(k).status));"),
        ("['Unfinished steps',gaps]", "['Open questions and gaps',gaps]"),
        ("</style>", """details.statement{margin:12px 0 6px;min-width:0}
.statement summary{font-size:13px;cursor:pointer;color:var(--link);font-weight:650}
.statement pre{max-width:100%;white-space:pre-wrap;overflow-wrap:anywhere;font-size:12.5px;
  line-height:1.55;background:var(--quiet);color:var(--ink);padding:12px;border-radius:8px;
  margin:9px 0;tab-size:2}
.statement .hint{font-size:12.5px}
</style>"""),
        ("function render(){", """function addStatement(place,i,expanded=false){
  const row=D.statements[termId(i)];
  if(!row)return;
  const [ty,axioms,extra]=row;
  const part=mk('details','statement');
  part.open=expanded;
  part.append(mk('summary','','Lean type and axioms'),mk('pre','',ty),
    mk('div','hint','Axioms used · '+(axioms.join(', ')||'none')));
  if(extra){
    const fields=mk('details','statement');
    fields.append(mk('summary','','Definition or field types'),mk('pre','',extra));
    part.append(fields);
  }
  place.append(part);
}
function render(){"""),
        ("line.append(cell,link(src(i)", "addStatement(cell,i);line.append(cell,link(src(i)"),
        ("'Declaration'),desc,links);", "'Declaration'),desc,links);addStatement(lower,selected,true);"),
        ("'short'", "'" + home["id"] + "'"),
        ("'Audit.paths_check'", json.dumps(home["lean"][0])),
        (r"replace(/^BoxMoments\./,'')", r"replace(/^BeyondBox\./,'')"),
        ("in the older proof. The companion argument bypasses it.", "or unproved implication."),
        ("either project. It omits external library internals and the challenge template.",
         "Beyond or its Box dependencies. It omits external library internals."),
        ("a geometric construction or identification", "a construction or identification"),
        ("<script>\n\"use strict\";", "<script>\n\"use strict\";\n(async function () {"),
        ("document.fonts.ready.then(draw);", """document.fonts.ready.then(draw);
})().catch(error => {
  document.getElementById('stats').textContent =
    'The graph could not load. Open the proof guide or use a recent browser with gzip support.';
  console.error(error);
});"""),
        ('type="application/json"', 'type="application/octet-stream"'),
        ("const D = JSON.parse($('data').textContent);", """const zipped =
  Uint8Array.from(atob($('data').textContent.trim()), ch => ch.charCodeAt(0));
const stream = new Blob([zipped]).stream().pipeThrough(new DecompressionStream('gzip'));
const D = await new Response(stream).json();"""),
    ]:
        assert a in page, a
        page = page.replace(a, b)
    content = box.encode(data).encode()
    compressed = bytearray(gzip.compress(content, mtime=0))
    compressed[9] = 255
    blob = base64.b64encode(compressed).decode("ascii")
    assert gzip.decompress(base64.b64decode(blob)) == content
    return page.replace("@@DATA@@", blob)


def readme(data):
    rows = data["decls"]
    nodes = {n["id"]: n for n in data["nodes"]}

    def jump(k):
        return f"[{nodes[k]['name']}](#step-{k})"

    chapters = ["The box theorem", "Overlapping measurements", "Sparse equations and plane curves",
                "Quadratic differences and gaps", "Moments and local laws", "Radicals and distinct fields",
                "Quadratic twists", "Further questions"]

    out = ["# Beyond Box Congruences · proof guide", "", data["stats"], "",
           f"[Download the interactive graph]({REPO}/raw/refs/heads/main/{PROJECT}/guide/ProofGraph.html)"
           " · [Read the paper](../paper/BeyondBoxCongruences.pdf) · [Inputs](../INPUTS.md)"
           " · [Project history](../../history.md)", "",
           "Save the HTML file and open it in a recent browser. The two views share a search box."
           " **Paper results** shows the argument and any outstanding steps."
           " **Lean declarations** follows references in statements and proof terms."
           " Open **Lean type and axioms** to inspect the hypotheses on a linked declaration."
           " **Trace to inputs** lists shortest paths to named premises.", "",
           "The types below each result in the graph are printed by Lean. They may use"
           " notation and omit implicit arguments. A theorem argument is a hypothesis,"
           " even when the proof uses only the standard axioms.", "",
           "The sketches track the main results. The declaration view reads each compiled module,"
           " including private proof bodies, and follows generated helpers to their next named"
           " source declarations. It retains just the part of Box reached from Beyond."
           " External library internals and unnamed helpers are omitted. A reference in a"
           " statement can record a hypothesis. Inspect the full theorem before applying it.", "",
           "## Find a proof", "",
           *[f"{j}. [{title}](#chapter-{j})" for j, title in enumerate(chapters, 1)], "",
           "## Where an argument stops", ""]
    for n in nodes.values():
        if n["status"] in ("gap", "limit", "model"):
            out += [f"* **{jump(n['id'])}** — {n['detail']}"]
    chapter = 0
    for n in nodes.values():
        i = int(n["key"].split()[1])
        if i != chapter:
            assert i == chapter + 1
            chapter = i
            out += ["", f'<a id="chapter-{i}"></a>', "", f"## {i}. {chapters[i-1]}", "",
                    "[Jump to the chapter list](#find-a-proof)", ""]
        out += [f'<a id="step-{n["id"]}"></a>', "",
                f"### {n['key']} · {n['name']}", "",
                f"**{LABELS[n['status']]}** · {n['detail']}", ""]
        if n["deps"]:
            out += ["Uses " + " · ".join(map(jump, n["deps"])), ""]
        section, anchor = n["paper"]
        links = [f"[Paper source](../paper/{section}.tex#L{anchor})"]
        for j in n["ids"]:
            name, m, line, *_ = rows[j]
            path = data["modules"][m][1].replace(".", "/")
            title = name.removeprefix("BeyondBox.")
            links.append(f"[\x60{title}\x60](../../box-congruences-and-moments/lean/{path}.lean#L{line})")
        if "url" in n:
            links.append("[Research reference](" + n["url"] + ")")
        if links:
            out += [" · ".join(links), ""]
    out += ["## Reproduce", "",
            "Build the Lean library and regenerate this guide from the repository root.", "",
            "\x60\x60\x60sh", "cd box-congruences-and-moments/lean",
            "lake build BeyondBox", "cd ../../beyond-box-congruences/guide",
            "python3 build.py --check", "\x60\x60\x60", "",
            "The paper-level dependencies come from \x60nodes.json\x60. Run \x60python3 build.py\x60"
            " after changes. Use Python 3.10 or newer. Compressed bytes can differ across zlib"
            " versions, so the check compares the decoded graph, the HTML reader and the guide.", "",
            "Source links in the offline graph use [the recorded proof revision](" +
            REPO + "/tree/" + data["pin"] + ").", ""]
    return "\n".join(out)


def unpack(s):
    pattern = r'(<script id="data" type="application/octet-stream">)([^<]+)(</script>)'
    m = re.search(pattern, s)
    assert m
    return s[:m.start(2)] + s[m.end(2):], gzip.decompress(base64.b64decode(m[2]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Reject stale graph or text")
    parser.add_argument("--cache", action="store_true", help="Reuse an index with identical sources")
    args = parser.parse_args()
    spec = json.loads((HERE / "nodes.json").read_text(encoding="utf-8"))
    pin, nodes = spec["pin"], spec["nodes"]
    assert re.fullmatch("[a-f0-9]{40}", pin)
    files = collect()
    data = json.loads(INDEX.read_text(encoding="utf-8")) if args.cache else export(files)
    validate(data, nodes, files)
    locate(data, nodes)
    data["statements"] = statements(nodes, data["fingerprint"], args.cache)
    rows = data["decls"]
    edges = sum(len(set(r[4] + r[5])) for r in rows)
    stats = (f"{len(nodes)} proof steps · {len(data['statements'])} statements"
             f" · {len(rows):,} named declarations · {edges:,} references")
    data.update(nodes=nodes, statuses=LABELS, stats=stats, paths=box.PATHS, pin=pin,
                leanBase=REPO + "/blob/" + pin + "/", base=REPO + "/blob/main/")
    home = next(n for n in nodes if n["id"] == spec["start"])
    page, guide = render(data, home), readme(data)
    output, notes = HERE / "ProofGraph.html", HERE / "README.md"
    if args.check:
        if notes.read_bytes() != guide.encode() or unpack(output.read_text(encoding="utf-8")) != unpack(page):
            raise SystemExit("The guide or graph is outdated")
    else:
        output.write_bytes(page.encode())
        notes.write_bytes(guide.encode())
    print(stats)


if __name__ == "__main__":
    main()
