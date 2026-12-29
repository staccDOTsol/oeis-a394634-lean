# Changelog

## 2026-12-29T14:15:00Z

- Initial release of `oeis-a394634-lean`.
- Added `OEISA394634.lean` (`226` lines, `9,322` bytes, SHA256 `33aeea17df46e243e32e60f2e2b981b4d47ddc6c0eb56ba6a3642a0f9c4f7eae`): standalone zero-import Lean `4.37.1` proof of the absorption identity, step divisibility criterion, strict monotonicity on the first half of every Pascal row, and universal LCM unboundedness (`k = 3 * lcmUpTo m - 1`) for OEIS A394634 (`formal-conjectures#12840`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all exported theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
