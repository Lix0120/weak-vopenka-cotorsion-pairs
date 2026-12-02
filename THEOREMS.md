# Theorem statements

Xiang Li, *Weak Vopěnka’s principle and cotorsion-pair completeness*, pp. 1–15. [Paper (PDF)](https://www.math.ucla.edu/~xiangli/papers/WVP-CPC.pdf)

Assume global choice. Let WVP be weak Vopěnka’s principle. Let CPC be the assertion that every cotorsion pair of right modules over every ring is complete. In the GBC declarations, the set domain, membership relation, and collection of classes are parameters. A class in a GBC model is a member of its collection of classes. [GBC axioms](WvpCpc/GBC/Axioms.lean#L48)

## §1. Inverse towers

**Theorem 1.1 (p. 2).** For a ring $`R`$, let $`T(R)`$ mean that every continuous inverse tower over $`\mathrm{Ord}`$ in $`\mathrm{Mod}\text{-}R`$ has a successor bonding map with a section. Lean gives both equivalences between WVP, $`\forall R\,T(R)`$, and $`T(\mathbb{Z})`$ in every GBC model. Continuity is at nonzero limits. The bonding maps are arbitrary module homomorphisms. [Tower](WvpCpc/GBC/ClassSystem.lean#L8) · [Section and equivalences](WvpCpc/GBC/TowerTheorem.lean#L27)

**Corollary 1.2 (p. 4).** In every GBC model, WVP implies CPC. For a cotorsion pair $`(\mathcal A,\mathcal B)`$ and a module $`X`$, completeness gives a short exact sequence $`0\to B\to A\to X\to0`$ with $`A\in\mathcal A`$ and $`B\in\mathcal B`$. The second approximation sequence is $`0\to X\to B'\to A'\to0`$ with $`B'\in\mathcal B`$ and $`A'\in\mathcal A`$. [Corollary](WvpCpc/GBC/Corollary.lean#L29) · [Completeness](WvpCpc/GBC/Approximations.lean#L78)

## §2. Precovers over one ring

**Theorem 2.1 (p. 5).** Let $`\kappa\geq\aleph_1`$. Suppose that for every $`X`$ of size greater than $`\kappa`$, there is no strongly unbounded subadditive coloring of the strictly comparable pairs in $`[X]^{\leq\kappa}`$ into $`\omega`$. WVP and CPC are each equivalent in Lean to the assertion that $`\underline{k}`$ has an $`\mathcal A`$-precover for every cotorsion pair $`(\mathcal A,\mathcal B)`$ over $`R_\kappa`$. The GBC theorem also allows $`\kappa=\aleph_0`$ under the same coloring hypothesis. [Theorem](WvpCpc/OneRing/Theorem.lean#L101) · [Ring and precover in GBC](WvpCpc/GBC/OneRingPrecover.lean#L33) · [Equivalences in GBC](WvpCpc/GBC/OneRingTheorem.lean#L12)

## §3. Generic weak Vopěnka’s principle

**Theorem 3.1 (p. 7).** CPC implies gWVP for every set-sized language of finitary relations. In the paper, gWVP is in terms of homomorphisms in every set-forcing extension. Lean uses dense decision relations for homomorphisms. In the native formulation, a filter meeting the decision set at every point gives a homomorphism. The equivalence with all homomorphisms in a material generic extension remains open in Lean. [GBC theorem](WvpCpc/GBC/GenericTheorem.lean#L45) · [Definition of gWVP](WvpCpc/GBC/GenericReverseSystem.lean#L22) · [Interpretation](WvpCpc/Generic/HomName.lean#L42)

**Corollary 3.2 (p. 9).** Let $`I`$ be the class of completely ineffable cardinals. Assume gWVP in the sense of Theorem 3.1. For every ordinal $`\theta`$ and every $`I`$-list $`U`$, Lean gives $`\kappa\in I`$ above $`\theta`$ with $`\{\xi\in I\cap\kappa:U_\xi=U_\kappa\cap\xi\}`$ completely ineffable in $`\kappa`$. The quantifier on $`U`$ is over class lists of the model. [Corollary](WvpCpc/GBC/IneffableCorollary.lean#L34) · [Corollary under CPC](WvpCpc/GBC/IneffableCorollary.lean#L51)

## §4. Grothendieck categories and set forcing

**Theorem 4.1 (p. 10), Grothendieck categories.** At each Lean universe $`u`$, CPC is equivalent to completeness of every cotorsion pair with generating left class in every Grothendieck abelian category with objects in universe $`u+1`$ and morphisms in universe $`u`$. For a category coded over a GBC model, the transfer theorem assumes an exact left adjoint to $`\mathrm{Hom}(U,-)`$ with invertible counit, for $`U`$ in the left class, and assumes that the class of object codes for the right class is in the model’s collection of classes. The equivalence from the Grothendieck hypotheses alone remains open for arbitrary GBC models. [Equivalence](WvpCpc/GabrielPopescu.lean#L11) · [Universes](WvpCpc/Grothendieck.lean#L38) · [GBC transfer](WvpCpc/GBC/GabrielPopescuTransfer.lean#L20)

**Theorem 4.1 (pp. 10, 12), set forcing.** The paper gives $`\mathrm{CPC}\Rightarrow\Vdash_P\mathrm{CPC}`$ for every set forcing $`P`$, with ground-model class names for the module classes. Lean gives both approximation sequences for sheaves of modules on the dense topology below every $`p\in P`$, with class membership in the regular-open algebra. The assertion for interpretations of arbitrary ground-model class names in $`V[G]`$ remains open in Lean. [Forcing assertion in Lean](WvpCpc/Forcing/Theorem.lean#L61) · [Definition](WvpCpc/Forcing/Theorem.lean#L43)

**Lemma 4.2 (p. 10).** Assume CPC. Let $`L:\mathrm{Mod}\text{-}R\to\mathcal E`$ be exact, with right adjoint $`\Gamma`$ and invertible counit. If $`\Gamma`$ preserves epimorphisms with kernel in $`\mathcal B`$, the cotorsion pair $`(\mathcal A,\mathcal B)`$ is complete. Lean gives the assertion for categories with independent universes for the ring, modules, objects of the target, and morphisms of the target. The version over a GBC model assumes a class of codes for $`\Gamma(\mathcal B)`$. [Lemma](WvpCpc/Transfer.lean#L13) · [GBC version](WvpCpc/GBC/ComplexLocalization.lean#L49)

## Appendices

**Corollary A.1 (p. 12).** Under the hypothesis of Theorem 2.1, Lean gives a right coherent ring $`S`$ and a cyclic right $`S`$-module $`N`$ with free resolution $`0\to S\to S\to N\to0`$. Each of WVP and CPC is equivalent to the existence of an $`\mathcal X`$-precover of $`N`$ for every cotorsion pair $`(\mathcal X,\mathcal Y)`$ over $`S`$. [Corollary](WvpCpc/Coherent/Corollary.lean#L11) · [GBC version](WvpCpc/GBC/CoherentCorollary.lean#L11)

**Proposition B.1 (p. 13).** Either hypothesis gives the coloring hypothesis of Theorem 2.1 in GBC.

- **(i)** For each $`X`$ of size $`>\kappa`$, there is a proper countably complete fine ideal $`J`$ on $`[X]^{\leq\kappa}`$ whose positive quotient $`P`$ has $`P\times P`$ with the $`\kappa^+`$-chain condition. [Part (i)](WvpCpc/GBC/FineIdealTheorem.lean#L12)
- **(ii)** For some $`P`$ with the same square chain condition, $`P`$ forces $`|\check\kappa|\geq\aleph_1`$ and either PID or $`\mathrm{ISP}(\mu)`$ for some regular $`\aleph_2\leq\mu\leq|\check\kappa|^+`$. The Lean hypothesis allows one condition to force the disjunction, with $`\mu`$ in the extension. [Part (ii)](WvpCpc/GBC/ISPTheorem.lean#L61) · [Forcing theorem](WvpCpc/GBC/PIDForcingTheorem.lean#L139)
