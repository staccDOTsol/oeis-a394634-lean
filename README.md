> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a394634-lean

Standalone zero-import Lean `4.37.1` formalization of Pascal row divisibility chains for [OEIS A394634](https://oeis.org/A394634) ([google-deepmind/formal-conjectures#12840](https://github.com/google-deepmind/formal-conjectures/pull/12840)).

## Proved theorems (ALL `k, i, m : Nat`, zero gaps)

1. **`choose_succ_mul`:** exact absorption identity `C(k, i + 1) * (i + 1) = C(k, i) * (k - i)` for all `k, i : Nat`.
2. **`choose_dvd_step_of_dvd_succ`:** for all `k, i : Nat` with `i < k`, `(i + 1) | (k + 1) -> C(k, i) | C(k, i + 1)`.
3. **`choose_strictMono_half`:** for all `k, i : Nat` with `2 * i + 1 < k`, `C(k, i) < C(k, i + 1)`.
4. **`pascal_div_chain_unbounded`:** for all `m : Nat`, letting `k = 3 * lcmUpTo m - 1`, the prefix `[C(k, 0), C(k, 1), ..., C(k, m)]` is a strictly increasing divisibility chain of exact length `m + 1` inside row `k` of Pascal's triangle. Hence the maximum divisibility chain length `L(k)` is unbounded.

## Honest scope

- **Proved:** Exact absorption identity, step divisibility criterion, strict monotonicity on the first half of every row, and universal LCM unboundedness (`forall m : Nat, exists k, L(k) >= m + 1`).
- **Open:** The full surjectivity conjecture (`forall n >= 1, exists k, L(k) = n`) remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA394634.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms`: `choose_zero_right` uses `0` axioms; `choose_eq_zero_of_lt`, `choose_succ_mul`, `choose_dvd_step_of_dvd_succ`, `choose_pos`, `choose_strictMono_half`, `lcmUpTo_pos`, `dvd_lcmUpTo`, `le_lcmUpTo`, `pascal_div_chain_unbounded` all strictly within `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
