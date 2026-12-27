# Interval majorants and minorants

The four Lean files in this directory adapt [CSLib Frontier at revision 866dfc40](https://github.com/cslib-community/cslib-frontier/tree/866dfc40e7c97b577ca6cb6142a04a68343f4e5d/CslibFrontier/Foundations/Analysis/SpecialFunctions) under the [Apache License 2.0](LICENSE.txt). Copyright and author credits are retained in each file. [The upstream notices](NOTICE.txt) apply to the projects and files they identify.

* Davide Paglieri and Samuel Schlesinger wrote the Fejér kernel development. We retained its normalization, identity, symmetry and positivity lemmas, removed the Chebyshev application and replaced two uses of the upstream sum tactic.
* Abdulrahman Diaa wrote the three files in the upstream BeurlingSelbergVaaler directory. We replaced the polynomial degree tactic in Basic with a direct Mathlib proof and updated imports throughout for Lean 4.37.1. The files keep the original namespaces.

The main references are J. D. Vaaler, *Some extremal functions in Fourier analysis*, Bulletin of the American Mathematical Society 12 (1985), 183–216, Theorems 19 and 20, and the [upstream documentation](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Analysis/SpecialFunctions/BeurlingSelbergVaaler/Interval.html). The files participate in the same build, axiom inspection and replay as our application. Line and module counts for the entire library include this directory. We claim no new interval approximation theorem here.
