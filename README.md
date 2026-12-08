# Defective Parking Functions on Random Trees and Mappings (Lean 4 & Analytic)

[![Verify Lean 4](https://github.com/sntntHb/defective-tree-parking-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/defective-tree-parking-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24832149.svg)](https://doi.org/10.5281/zenodo.24832149)
[![unsolved-science PR #4388](https://img.shields.io/badge/unsolved--science-PR%20%234388-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4388)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(Init--only)-brightgreen)](#lean-4-axiom-audit)

Formal and analytic resolution of **Open Problem (5)** of Lackner and Panholzer (2016), highlighted in Andrej Srakar, *Short survey of results and open problems for parking problems on random trees* (`arXiv:2505.15826`, lines 662–667 and 962–970; Catalog ID `FORM-21022`; submitted via [`Okidoki9903/unsolved-science#4388`](https://github.com/Okidoki9903/unsolved-science/pull/4388)).

## Zenodo Archive

- **Version `v1.0.0` DOI:** [`10.5281/zenodo.24832149`](https://doi.org/10.5281/zenodo.24832149) ([Record 24832149](https://zenodo.org/records/24832149))
- **Concept DOI (all versions):** [`10.5281/zenodo.24832146`](https://doi.org/10.5281/zenodo.24832146)

## Scope & Main Results

| Component | Result | Method / Verification |
| --- | --- | --- |
| **Defective mapping–tree trajectory equivalence** | For all $n \ge 1$, $m \ge 0$, $k \ge 0$, every preference sequence $s \in [n]^m$, and every trajectory $O$: $\mathrm{countMappingsWithTraj}(n, s, O) = n \cdot \mathrm{countTreesWithTraj}(n, s, O)$, yielding $M(n,m,k) = n F(n,m,k)$ and $D^{(M)}(n,m,k) = n D^{(F)}(n,m,k)$, plus Abelian permutation invariance and Moon-type weighted tree sums | **Standalone Pure Lean 4.36.0** (`Init`-only) + Python `verify_all.py` |
| **Trivariate EGF & exact closed-form** | Exact functional equation $y\Phi = z e^{uy+\Phi} + (y-1)E$ with $E = z e^{\Phi_0}$, Lagrange–Bürmann parameterization $y_0 = z e^{(1+2u)y_0 - u y_0^2}$, $E = y_0 - u y_0^2$, and closed-form finite sum for $F(n,m,k)$ and $M(n,m,k)$ | **Analytic proof** (`REPORT.md`) + exact `Fraction` checks in `verify_all.py` |
| **Subcritical defect law ($0 < \rho < 1/2$)** | Limiting PGF $S_\rho(y)$ and limiting mean $\mu(\rho) = \frac{(1 - 2\rho)^{3/2} + 3\rho - 1}{3(1 - 2\rho)}$ for $m = \lfloor \rho n \rfloor$ | **Analytic singularity analysis** (`REPORT.md`) + numerical convergence checks in `verify_all.py` |

*Scope note:* Critical ($\rho = 1/2$) and supercritical ($\rho > 1/2$) asymptotic scaling regimes remain out of scope beyond the exact closed-form enumeration valid for all $(n, m, k)$.

## Files

- [`DefectiveTreeParking.lean`](DefectiveTreeParking.lean) — Standalone pure Lean 4.36.0 (`Init`-only, zero external imports, zero custom axioms) formalization (`5,873` lines).
- [`verify_all.py`](verify_all.py) — Python stdlib-only exact verification suite (`M = n F` and `D^(M) = n D^(F)` brute-force checks for $n = 1..4$, full trajectory equivalence, Abelian swaps, exact `Fraction` EGF checks up to $n \le 6, m \le 8$, subcritical PGF convergence, and Lean hygiene).
- [`REPORT.md`](REPORT.md) — Verbatim statement, 2016–2026 prior-art audit, complete proofs, `#print axioms` audit, and verification outputs.

## Reproduction

```bash
lean DefectiveTreeParking.lean
python3 verify_all.py
```

## Lean 4 Axiom Audit

All 8 main theorems (`parkOcc_comm`, `finalOcc_perm`, `defect_perm`, `moon_weighted_tree_sum`, `treeExtCount_root`, `countMappingsWithTraj_eq_n_mul_trees`, `M_nmk_eq_n_mul_F_nmk`, `D_M_nmk_eq_n_mul_D_F_nmk`) compile cleanly with Lean `v4.36.0` (exit code 0, zero warnings) and depend solely on `[propext, Classical.choice, Quot.sound]`.

## Citation

- Survey: A. Srakar, *Short survey of results and open problems for parking problems on random trees*, `arXiv:2505.15826` (2025).
- Original problem: M.-L. Lackner and A. Panholzer, *Parking functions for mappings*, *Journal of Combinatorial Theory, Series A* 142 (2016), 1–28.
