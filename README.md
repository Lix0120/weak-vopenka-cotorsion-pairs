# Weak Vopěnka’s principle and cotorsion-pair completeness

Xiang Li · [Paper (PDF)](https://www.math.ucla.edu/~xiangli/papers/WVP-CPC.pdf) · [Theorem statements in Lean](THEOREMS.md)

**Theorem 1.1.** Assume global choice. For a ring $`R`$, let $`T(R)`$ mean that in every continuous inverse tower $`(P_\alpha,p_{\alpha\beta})_{\alpha\leq\beta\in\mathrm{Ord}}`$ of right $`R`$-modules, some $`p_{\alpha,\alpha+1}`$ has a section. Then weak Vopěnka’s principle, $`\forall R\,T(R)`$, and $`T(\mathbb{Z})`$ are equivalent. [Theorem 1.1](WvpCpc/GBC/TowerTheorem.lean#L34)

**Corollary 1.2.** Under weak Vopěnka’s principle, every cotorsion pair of right modules over every ring is complete. [Corollary 1.2](WvpCpc/GBC/Corollary.lean#L29)

## Build

Lean `v4.17.0-rc1`. [mathlib revision](lake-manifest.json)

```sh
lake exe cache get
lake build WvpCpc WvpCpc.GBC.ForcingNormalizedNames WvpCpc.GBC.GabrielPopescuTransfer WvpCpc.GBC.GabrielTensorRelations
```
