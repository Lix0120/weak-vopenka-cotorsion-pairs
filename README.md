# Weak Vopěnka’s principle and cotorsion-pair completeness

Lean 4 formalization of results from Xiang Li’s [paper](https://www.math.ucla.edu/~xiangli/papers/WVP-CPC.pdf).

**Corollary 1.2.** In every two-sorted model of Gödel–Bernays set theory with global choice (GBC), weak Vopěnka’s principle implies that every cotorsion pair of right modules over any ring is complete. [Lean proof](WvpCpc/GBC/Corollary.lean#L28-L36)

Theorem 4.1 is formalized for rings, modules, and hom sets in the same Lean universe. The forcing assertion has a proof in Boolean-valued sheaf semantics. The formalization of Theorem 4.1 for arbitrary two-sorted models of GBC remains incomplete. [Theorem index](WvpCpc.lean)

## Build

Lean `v4.17.0-rc1`, mathlib commit `3f3d91282978cae413d2503f13799a56a5afc626`. The commands assume Elan and the repository root as the working directory.

```sh
lake exe cache get
lake build
```
