# Coupled semiclassical backreaction through pre-horizon radiative turnaround

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24734582.svg)](https://doi.org/10.5281/zenodo.24734582)

## Abstract

In causal two-shell radiative collapse obeying the dominant energy condition, an outgoing radiation pulse emitted strictly before any trapped surface forms can bring an outer pressureless dust shell to instantaneous rest at R_col = 2 M_0 (1 + eps) > 2 M_0. On a fixed classical background, the stopped shell subsequently crosses R = 2 M_0 with proper radial speed w_cross = sqrt(eps) -> 0, driving renormalized four-dimensional vacuum stresses past classical horizon curvature before horizon formation and without bound at horizon crossing. Here we derive a self-contained causal preparation lemma and solve the coupled semiclassical Einstein and Israel junction equations after turnaround across three canonical field-shell couplings, without Vaidya or zero-redshift restrictions on the master geometry. First, for a transparent dust shell in the Kruskal-regular Unruh state of the collapsed inner core (L_H = C_eff m_P^2 / M_0^2), active gravitational repulsion from negative radial vacuum pressure makes the nonlinear turnaround system integrable in elementary form: for Lambda = L_H / eps > 1/2, the shell undergoes a transient quantum gravitational bounce before recapture and obeys a universal horizon-crossing speed floor w_cross(eps) >= (sqrt(2) + 1) sqrt(L_H), capping horizon-crossing vacuum energy density below (3 - 2 sqrt(2)) / (4 sqrt(3)) = 2.48% of classical horizon curvature for all eps > 4 L_H^2. In the controlled large-N species limit C_eff > 1/32, the entire transparent bounce occurs at super-Planckian proper separation Delta s_bounce = sqrt(32 C_eff) l_P > l_P, whereas at N = 1 Standard Model (Delta s_bounce = 0.095 l_P) transparent infall enters the Planck-length skin before bouncing. Second, in a phenomenological Vaidya-sink benchmark where a zero-pressure shell absorbs negative-energy flux directly, Bernoulli-linear integration yields an exact apparent-horizon avoidance threshold Lambda_crit^abs(delta) = 0.30413 delta (at delta = 0.1), above which the outer shell reverses infall before an outer horizon forms. Third, for an order-reduced reflecting shell, a decoupled Riccati equation yields the exact rational threshold Lambda_crit^refl(delta) = delta / [4(1 + delta)], achieving super-Planckian horizon avoidance (Delta s_crit > l_P) even at N = 1 for light envelopes delta <= 0.01, while incoming-vacuum Doppler asymmetry injects strict negative damping that renders every quasi-static Boulware-supported thin-shell equilibrium dynamically unstable.

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | Compiled manuscript (6 pages) |
| [`paper.tex`](paper.tex) | LaTeX source |
| [`paper.bib`](paper.bib) | Structured BibTeX references |
| [`semiclassical-backreaction-figure.pdf`](semiclassical-backreaction-figure.pdf) | Vector PDF figure |
| [`SemiclassicalBackreaction/`](SemiclassicalBackreaction/) | Zero-dependency Lean 4.35.0 formalization (21 theorems, `leanchecker --fresh` verified) |
| [`anc/`](anc/) | Verification scripts (`anc/verify.py`, `anc/check_semiclassical_backreaction.py`) and recorded output |

## Checking the proofs and computations

```bash
python3 anc/verify.py
python3 anc/check_semiclassical_backreaction.py
lake build
lake env lean AxiomAudit.lean
lake env leanchecker --fresh SemiclassicalBackreaction
```

## Citing this paper

```bibtex
@misc{maciejewski2026backreaction,
  author = {Maciejewski, Tom},
  title  = {Coupled semiclassical backreaction through pre-horizon radiative turnaround},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.24734582},
}
```

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code and formalization files are under the [MIT License](LICENSE-CODE).
