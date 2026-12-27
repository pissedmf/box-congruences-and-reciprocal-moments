// Compile with g++ -O3 -std=c++17 Titchmarsh_Check.cpp -o titchmarsh
// Run ./titchmarsh or ./titchmarsh --classes for the 56 individual classes.
// Fixed limits use about 61 MiB of memory. No data files are required.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
constexpr int limit = 500;
constexpr int xmax = 8 * limit * limit * limit + 1;
constexpr int cutoff = 10'000'000;
static_assert(1LL * cutoff * cutoff >= xmax && cutoff < xmax);

// Bit i of each mask corresponds to coordinate i in the order a, b, c.
// The first mask marks even entries, the second marks negative Liouville signs.
using Classes = std::array<long double, 64>;

int liouville(int a) {
    int sign = 1;
    for (int p = 2; p * p <= a; ++p) {
        while (a % p == 0) {
            a /= p;
            sign = -sign;
        }
    }
    return a == 1 ? sign : -sign;
}

void record(Classes& classes, std::array<int, 3> values,
            const std::array<int, 2 * limit + 1>& signs, long double weight) {
    // The values start sorted. next_permutation visits each distinct order once.
    do {
        int even = 0, negative = 0;
        for (int i = 0; i < 3; ++i) {
            if (values[i] % 2 == 0) even |= 1 << i;
            if (signs[values[i]] < 0) negative |= 1 << i;
        }
        assert(even != 0);  // abc+1 would otherwise be even and greater than 2.
        classes[8 * even + negative] += weight;
    } while (std::next_permutation(values.begin(), values.end()));
}
}  // namespace

int main(int argc, char** argv) {
    const bool detail = argc == 2 && std::string(argv[1]) == "--classes";
    if (argc > 1 && !detail) {
        std::cerr << "Usage: " << argv[0] << " [--classes]\n";
        return 1;
    }
    // Index j stores the status of 2j+1. All queried products exceed 2.
    std::vector<bool> composite(xmax / 2 + 1, false);
    composite[0] = true;
    std::unordered_map<int, int> proper_power_base;
    long double product = 1;
    for (std::int64_t p = 2; p <= cutoff; p += (p == 2 ? 1 : 2)) {
        if (p != 2 && composite[p / 2]) continue;
        product *= 1 + (2 * p - 1.0L) / p / p / (p - 1);
        if (p * p > xmax) continue;
        for (auto t = p * p; t <= xmax; t *= p)
            proper_power_base.emplace(static_cast<int>(t), static_cast<int>(p));
        if (p > 2) {
            for (auto t = p * p; t <= xmax; t += 2 * p) composite[t / 2] = true;
        }
    }
    std::cout << std::setprecision(16)
              << "# Euler product through " << cutoff << " = " << product
              << "\n# Tail bound gives upper estimate "
              << product * std::exp(2.0L / cutoff) << '\n'
              << "# Y  prime_triples  proper_power_triples  Lambda/Y^3  prime_log/Y^3\n";
    std::array<int, 2 * limit + 1> signs{};
    for (int a = 1; a <= 2 * limit; ++a) signs[a] = liouville(a);
    Classes classes{};
    for (int y : {10, 25, 50, 100, 200, 300, 400, limit}) {
        long double prime_weight = 0, power_weight = 0;
        std::int64_t primes = 0, powers = 0;
        for (int a = y + 1; a <= 2 * y; ++a) {
            for (int b = a; b <= 2 * y; ++b) {
                for (int c = b; c <= 2 * y; ++c) {
                    const int n = a * b * c + 1;
                    const int mult = a == c ? 1 : (a == b || b == c ? 3 : 6);
                    if ((n & 1) && !composite[n / 2]) {
                        const auto weight = std::log(static_cast<long double>(n));
                        primes += mult;
                        prime_weight += mult * weight;
                        if (detail && y == limit)
                            record(classes, {a, b, c}, signs, weight);
                    } else if (const auto it = proper_power_base.find(n);
                               it != proper_power_base.end()) {
                        powers += mult;
                        power_weight += mult * std::log(static_cast<long double>(it->second));
                    }
                }
            }
        }
        const long double volume = y * y * y;
        std::cout << y << ' ' << primes << ' ' << powers << ' ' << std::setprecision(13)
                  << (prime_weight + power_weight) / volume << ' ' << prime_weight / volume << '\n';
        if (detail && y == limit) {
            const auto mass = std::accumulate(classes.begin(), classes.end(), 0.0L);
            assert(std::abs(mass - prime_weight) < 1e-9L * prime_weight);
            std::cout << "# Y = " << y << ", log-weighted primes only\n"
                      << "# even_mask  negative_Liouville_mask  fraction_of_mass\n";
            for (int i = 8; i < 64; ++i)
                std::cout << i / 8 << ' ' << i % 8 << ' ' << classes[i] / mass << '\n';
        }
    }
}
