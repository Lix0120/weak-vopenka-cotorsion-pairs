import WvpCpc.Tower.Kernels
import WvpCpc.Triangular.Quotient
import WvpCpc.Transfer
import WvpCpc.GabrielPopescu
import WvpCpc.Wilson.Cardinal
import WvpCpc.Tower.Theorem
import WvpCpc.Tower.Reflection
import WvpCpc.GraphGroups.AlmostFull
import WvpCpc.GraphGroups.Factorization
import WvpCpc.GraphGroups.Padic
import WvpCpc.GraphGroups.IntegralVectors
import WvpCpc.Completeness.CPC
import WvpCpc.Precover
import WvpCpc.OneRing.Theorem
import WvpCpc.Generic.Theorem
import WvpCpc.Coherent.Corollary
import WvpCpc.Colorings.Proposition
import WvpCpc.Colorings.GuessingBound
import WvpCpc.Colorings.Names
import WvpCpc.GBC.Theorems
import WvpCpc.GBC.EnoughInjectives
import WvpCpc.GBC.WilsonCritical
import WvpCpc.GBC.WilsonStageRestrictions
import WvpCpc.GBC.InjectiveModules
import WvpCpc.GBC.Zorn
import WvpCpc.GBC.Corollary
import WvpCpc.GBC.ClassSystemContinuity
import WvpCpc.GBC.GraphThinning
import WvpCpc.GBC.GraphPresheafMaps
import WvpCpc.GBC.CategoryRingCorners
import WvpCpc.GBC.AdicApproximation
import WvpCpc.GBC.AdicIndependence
import WvpCpc.GBC.PresheafFamilies
import WvpCpc.GBC.PresheafAugmentation
import WvpCpc.GBC.GraphExtensions
import WvpCpc.GBC.GraphModuleEvaluation
import WvpCpc.GBC.SupportSections
import WvpCpc.GBC.PresheafGluingEquiv
import WvpCpc.GBC.DiscrepancyColoring
import WvpCpc.GBC.AffineFiberSections
import WvpCpc.GBC.FiniteAffineSections
import WvpCpc.GBC.OneRingTheorem
import WvpCpc.GBC.TerminalCyclic
import WvpCpc.GBC.ChartSectionZero
import WvpCpc.GBC.FiberCoordinates
import WvpCpc.GBC.AdicTranscendence
import WvpCpc.GBC.AdicContinuity
import WvpCpc.GBC.WordCardinality
import WvpCpc.GBC.GraphModuleFunctor
import WvpCpc.GBC.GraphColimitNaturality
import WvpCpc.GBC.GraphCountableFactor
import WvpCpc.GBC.GraphEndomorphismRing
import WvpCpc.GBC.CollapseSplitting
import WvpCpc.GBC.RelationalSection
import WvpCpc.GBC.RelationalCharts
import WvpCpc.GBC.GraphGroupLifting
import WvpCpc.GBC.GraphCountableCoefficients
import WvpCpc.GBC.TowerTheorem
import WvpCpc.GBC.GenericTheorem
import WvpCpc.GBC.IneffableCorollary
import WvpCpc.GBC.FineIdealTheorem
import WvpCpc.GBC.PIDCover
import WvpCpc.GBC.PIDGroundBound
import WvpCpc.GBC.PIDForcedDescent
import WvpCpc.GBC.PIDForcingTheorem
import WvpCpc.GBC.PIDGenericModel
import WvpCpc.GBC.CountableGeneric
import WvpCpc.GBC.PIDTheorem
import WvpCpc.GBC.PIDForceable
import WvpCpc.GBC.ISPTheorem
import WvpCpc.GBC.ISPForceable
import WvpCpc.GBC.CoherentCorollary
import WvpCpc.GBC.TriangularQuotient
import WvpCpc.GBC.MaterialModuleCat
import WvpCpc.GBC.ComplexTotal
import WvpCpc.GBC.ComplexEquivalence
import WvpCpc.GBC.ComplexDegreewise
import WvpCpc.GBC.ComplexMaterialCPC
import WvpCpc.GBC.ComplexClassCodes
import WvpCpc.GBC.MaterialAbelian
import WvpCpc.GBC.ComplexCPC
import WvpCpc.GBC.ComplexLocalization
import WvpCpc.GBC.IntegerLinearity
import WvpCpc.GBC.PrecoverBound
import WvpCpc.GBC.WilsonSection
import WvpCpc.GBC.BondingMaps
import WvpCpc.GBC.LimitFormula
import WvpCpc.GBC.ClassChoice
import WvpCpc.Forcing.Theorem

/-!
# Weak Vopěnka’s principle and cotorsion-pair completeness

Xiang Li, *Weak Vopěnka’s principle and cotorsion-pair completeness*,
[author’s PDF](https://www.math.ucla.edu/~xiangli/papers/WVP-CPC.pdf),
15 pages, library copy of 26 November 2026. The website and library PDFs have
the same SHA-256 (`380b63e5b853847faf535dc9e679143efaf03581c64de87c2b4a52c2f23b9d5a`).

| Target | Paper | Lean declaration in `Cotorsion.InverseSystem` |
| --- | --- | --- |
| B1 | Theorem 1.1, proof of (3) ⇒ (1), p. 3 | `continuous_no_sections`, `limitEquiv` |
| B2 | Corollary 1.2, proof, p. 4 | `surjective` |
| B3 | Corollary 1.2, proof, p. 4 | `continuous_kernels`, `kernelLimitEquiv` |

The declaration `Cotorsion.lemma_4_2` gives the universe-bounded form of Lemma 4.2.
For the matrix quotient, `Triangular.quotientEquiv` is the ring isomorphism from the upper
triangular matrix ring modulo the (0,2) ideal to its five-coordinate presentation.
`Triangular.complexEquivalence` gives the equivalence between three-term complexes
of right R-modules and right modules over the quotient ring.
`complete_shortComplex_of_cpc` gives completeness in the category of complexes.
`Transfer.cokernel_shortExact`, `Transfer.left_class` and `Transfer.right_class`
give the short exact sequence after the cokernel functor and the two class memberships.
`complete_of_precovers` is Salce's lemma under enough injectives.

For Corollary 1.2 and Theorem 2.1, `corollary_1_2` gives WVP ⇒ CPC at universe $u$.
For Theorem 2.1, `exists_precover_of_cpc` gives (2) ⇒ (3) for every right module
over every ring in the given universes. Under the coloring hypothesis of Theorem 2.1,
`theorem_2_1` gives WVP ↔ CPC ↔ the precover assertion for the cyclic module over
the ring $R_κ$. `CPC.{r,m}` quantifies over rings in
`Type r` and right modules in `Type m`.

In §3, `theorem_3_1` gives CPC ⇒ gWVP for set-sized relational languages.
`corollary_3_2` gives the completely ineffable agreement set for every I-list under gWVP.
`corollary_3_2_of_cpc` gives the conclusion under CPC by Theorem 3.1.

In Appendix A, `Cotorsion.corollary_A_1` gives a right coherent ring S and a
cyclic module N with a resolution $0→S→S→N→0$ and the equivalences of Theorem 2.1.
For the forcing assertion of Theorem 4.1, `Forcing.theorem_4_1_forcing` gives
$\mathrm{CPC}^{u,u}\Rightarrow\mathrm{ForcesCPC}(P)$ for every preorder $P$ in universe $u$.
The interpretation is in Boolean-valued sheaf semantics. For every condition $p$,
ring sheaf on $P_{\le p}$, and pair of orthogonal class names, the two
completeness sequences are short exact at every $q\le p$.
In Appendix B, `Colorings.proposition_B_1_i` gives the coloring hypothesis of
Theorem 2.1 from the square chain condition for the quotient by a fine ideal.
In Proposition B.1(ii), `proposition_B_1_ii_pid` gives the PID alternative for Boolean names,
including names for countable subsets and countable sequences.
`proposition_B_1_ii_isp` gives the ISP alternative in the stationary guessing-model
formulation on a named set and its power set. `isp_iff_ISPAt` gives the equivalence
with the material $H(θ)$ formulation for the two-element Boolean algebra. `Cotorsion.proposition_B_1`
gives the disjunction of (i) and (ii).
In two-sorted GBC, `GBC.generated_model` gives elementary class comprehension,
class replacement and global choice over the material sets with arbitrary class
parameters. `GBC.full_modelWVP_iff` identifies WVP in the full class model
with categorical WVP at universe $u$. `GBC.full_modelCPC_iff` gives the same comparison for CPC
with set-coded rings, right modules, linear maps, and short exact sequences.
`GBC.corollary_1_2` and `GBC.theorem_2_1` give Corollary 1.2 and Theorem 2.1 in the full class model.
`GBC.Model.classRecursion` gives recursion along the internal ordinals for a class function of set histories
in each two-sorted GBC model. The cumulative hierarchy is a class in each material class model.
`GBC.Model.class_uniformization` gives a class selector for every class relation in every GBC model.
`GBC.SatisfiesWVP` and `GBC.SatisfiesCPC` are the two-sorted assertions.
`GBC.InternalModule.nonsplitExtension_choice` gives the nonsplit extension at a successor stage
in every GBC model. `GBC.InternalModule.Diagram.exists_limit` gives the inverse limit
of each set-coded diagram of right modules in the same model.
`GBC.InternalModule.Diagram.ordinalTower` gives the continuous tower over the ordinals of the model.
The bonding maps are surjective by `GBC.InternalModule.Diagram.IsRecursion.bonding_surjective`.
For the kernels, `IsRecursion.kernelCofiltration` gives continuity and
`IsRecursion.cofiltration_step` gives orthogonality of the successor kernels before the first left-class stage.
`Model.nontrivial_at_closure_points` gives a graph homomorphism at ordinal closure points under WVP.
`IsRecursion.section_of_projection` gives a section from the module and the projection in Wilson’s argument.
`InternalModule.Cofiltration.orthogonal` gives the dual Eklof lemma in every model of GBC.
`Wilson.Presents.homEquiv` gives the equivalence between the two sets of homomorphisms
for the colored graph and its graph code.
`Wilson.nontrivial_powerHom_of_modelWVP` gives a homomorphism of the pointed power structures
at two closure stages. `Wilson.Term.los` gives Łoś’s theorem for the quotient of the finitely supported terms.
`Wilson.Term.collapse_seed` gives Claim 3.9 of Wilson for the Mostowski collapse of the quotient.
`Wilson.strength_at_closure_points` gives a local elementary embedding with a critical point
and agreement on the class at every smaller cut of the target stage.
`Wilson.kunen_bound` gives the rank bound for fixed ordinals.
At the critical point $κ$, `IsRecursion.embedding_at_critical_point` gives
$H_{κ+1}⊆j(H_κ)$ and $j(x)=x$ for each scalar and each $x∈X_i$ with $i<κ$.
`InternalModule.special_precovers_of_split_towers` gives special precovers from sections of the towers.
`InternalModule.complete_of_precovers` gives completeness from special precovers and enough injectives.
`InternalModule.exists_injective_extension` gives enough injectives in every GBC model.
Thus, `InternalModule.complete_of_special_precovers` gives completeness from special precovers.
In every GBC model, `OrdinalSystem.exists_section_of_modelWVP` gives (1) ⇒ (2)
of Theorem 1.1. The section at $κ$ is $q_{κ+1}∘(j↾P_κ)$.
`OrdinalSystem.continuous_no_sections` gives the continuous tower in the proof of (3) ⇒ (1)
from the inverse system of modules. `GBC.satisfiesCPC_of_satisfiesWVP` gives Corollary 1.2
in every two-sorted GBC model.
In Theorem 2.1, `GBC.exists_precover_of_satisfiesCPC` gives (2) ⇒ (3).
`ReverseGraphSystem.increasing_sizes` gives a subsequence with increasing vertex cardinalities.
`InternalModule.cogenerated_pair` gives the pair cogenerated by the kernels $K_i$,
and `InternalModule.no_precover_of_cardinal` gives the cardinal bound on a precover in §2 and §3.
In §2, `ReverseGraphSystem.unique_presheaf` gives the unique element of $F_α(H_β)$.
The restriction maps preserve identity and composition. `BoundedGraph.skeleton` gives the
representatives in §2, including the complete graph on $κ$. `BoundedGraph.injectiveMonoid`
gives the injective arrows, their zero products, and the unit. `BoundedGraph.twoElementAlgebra_ring`
gives $R_κ$ over the field of two elements. `BoundedGraph.Presheaf.stage_family` and
`BoundedGraph.Presheaf.injections_family` give the classes of modules $E_α$ and $M_β$.
The natural transformations in `PresheafModule` give $u_β$, $ε_α$, and $ι_β$.
`BoundedGraph.Presheaf.augmentations` gives surjectivity of $u_0$ and $ε_α$.
`Presheaf.kernel_sequence` gives $0→K_α→E_α→k→0$, and `Presheaf.kernel_family` gives the class of kernels.
`Presheaf.augmentation_inclusion` gives $ε_βι_β=u_β$, and `Presheaf.vertices_in_module` gives $|H_β|≤|M_β|$.
`BoundedGraph.Charts.moduleEvaluation` gives the evaluation bijection for every right $R_κ$-module.
For a compatible family in the linearization of $F$, `Charts.stable_support` gives the bijections of
supports above a stage of maximal size. `Charts.support_elements` gives a compatible family in $F$
extending each generator in those supports.
`Presheaf.hom_injections_kernel_zero` gives $\operatorname{Hom}_{R_κ}(M_β,K_α)=0$ for every $α,β>0$
by gluing on the tail and the uniqueness of the element of $F_α(H_β)$.
`Charts.unique_section_iff_fiberFamily` gives the equivalence between a unique section of an
extension and a compatible family of lifts, using equation (1).
`Presheaf.unique_section_of_coloring` gives the unique splitting of each extension.
`Presheaf.no_precover_of_colorings` gives a cotorsion pair over $R_κ$ for which $k$ has no precover
by the left class under $¬\mathrm{WVP}$ and the coloring hypothesis.
`BoundedGraph.theorem_2_1` gives WVP ↔ CPC ↔ the precover assertion in every two-sorted model of GBC.
`Presheaf.terminal_cyclic` gives $k=δ_{H_0}R_κ$.
`Wilson.NaturalNumbers.discrepancy_coloring` gives the two subadditivity inequalities
for $c(A,B)=\max(\{0\}∪F(A,B))$ from the symmetric-difference inclusion in the splitting claim.
`DirectedSet.InverseSystems.finite_exceptions` gives internal finiteness of the exceptional
coordinates. The augmentation kernel at $U$ has basis $δ_x-δ_{z|U}$ for $x≠z|U$.
`Charts.coordinate_sections_zero` gives zero for a compatible family in the kernel.
`Charts.Translations.allowed_nonempty` gives a vector satisfying all projected section constraints at each stage.
In §3, `RelationalLanguage.PartialMaps.name` gives a homomorphism name from
compatible maps on finite collapse conditions. `InverseSystems.coherent_projections`
gives compatible lifts by projection onto the coordinates in the hull.
`InverseSystems.exists_winning_lift` gives a winning reply over every first stage.
`RelationalLanguage.GenericReverseSystem.thin` gives the subsequence of increasing cardinalities.
`Charts.section_of_no_collapse_thread` gives a splitting of the module extension
if the distinguished presheaf element is the only thread in the collapse.
For every material finitary relational language, `GenericReverseSystem.collapse_thread_eq`
gives the distinguished element at every collapse condition.
`GenericReverseSystem.section_of_reduced_basis` gives a section for the system
of coefficient vectors under the basis restriction and difference formulas.
`RelationalLanguage.Presheaf.kernel_sequence` gives $0→K_α→E_α→k→0$ over the
relational category algebra. `Presheaf.kernel_class` gives the class of codes of $K_α$.
`Presheaf.augmentation_inclusion` gives $ε_β ι_β=u_β$.
`GenericReverseSystem.vertices_in_module` gives $|H_β|≤|M_β|$ by the singleton inclusions.
`GenericReverseSystem.stage_orthogonal` and `stage_hom_zero` give
$\operatorname{Ext}^1_R(M_β,K_α)=0$ and $\operatorname{Hom}_R(M_β,K_α)=0$.
`Cotorsion.GBC.theorem_3_1` gives $\mathsf{CPC}⇒\mathsf{gWVP}$ for every
set-sized finitary relational language in every two-sorted model of GBC.
In Corollary 3.2, let $I$ be the class of completely ineffable cardinals.
`GBC.corollary_3_2` gives $κ∈I$ above $θ$ for every ordinal $θ$ and every class list $(U_ξ)_{ξ∈I}$
with $U_ξ⊆ξ$. The set ${ξ∈I∩κ:U_ξ=U_κ∩ξ}$ is completely ineffable in $κ$.
`GBC.corollary_3_2_of_cpc` gives the assertion under CPC by Theorem 3.1.

In Appendix A, `BoundedGraph.Presheaf.completeGraph_augmentation` gives
$0→J→M_0→k→0$, $M_0$ as a summand of $R_R$, and $\mathrm{Hom}_R(J,k)=0$.
`InternalModule.CoherentEnd.ring_axioms` and `CoherentEnd.phi_module` give $\mathrm{End}_R(G)$ and its right module $\mathrm{Hom}_R(G,X)$.
For $G=U^{(θ)}$ and $K⊆G^n$, `CoherentEnd.DirectSum.universal_map_of_finite_power` gives
$q:G→K$ with $\mathrm{Hom}_R(G,K)=q\mathrm{End}_R(G)$.
`DirectSum.relations_principal` gives one generator for the kernel of every row $S^n→S$.
`BoundedGraph.Presheaf.coherent_test_module` gives a right coherent ring $S=\operatorname{End}_R(G)$
and a cyclic $S$-module $Y=\mathrm{Hom}_R(G,k)$ with $0→S→S→Y→0$.
In every two-sorted GBC model, `GBC.corollary_A_1` gives the equivalence of WVP, CPC, and
the existence of a precover of $Y$ by the left class of every cotorsion pair over $S$.

In Proposition B.1(i), `GBC.proposition_B_1_i` gives the coloring hypothesis
of Theorem 2.1 from the fine ideals in every two-sorted GBC model.
`GBC.ForcingOrder.BitName.approximation` gives the $κ^+$-approximation argument from the chain condition on $P×P$.
`GBC.wvp_iff_cpc_of_stronglyCompact` gives WVP ↔ CPC if $κ^+$ is $ω_1$-strongly compact.
Under PID in the ground model, `Wilson.DirectedSet.bounded_subsetsLE_of_pid` gives
the coloring bound on $[X]^{≤κ}$.
`ForcingOrder.CheckNames.ground_cover` gives a ground set of size $≤κ$ for the possible
values of a function name on a ground set of size $≤κ$ under the square chain condition.
`ForcingOrder.Generic.forcing_theorem` gives the truth lemma for first-order formulas in the generic extension.
`GBC.proposition_B_1_ii_pid` gives the coloring hypothesis in every two-sorted GBC model
if $P×P$ is $κ^+$-cc and a condition forces PID and $|\check κ|≥ℵ_1$.
`GBC.wvp_iff_cpc_of_forceable_pid` gives WVP ↔ CPC if a condition in a set forcing forces PID.
`GBC.proposition_B_1_ii` gives the coloring bound for the forced disjunction of PID
and the guessing-model principle in Proposition B.1(ii).
`GBC.wvp_iff_cpc_of_forceable_isp` gives WVP ↔ CPC if a condition forces ISP at
some regular $μ≥ℵ₂$.

For §4 in a GBC model, `InternalModule.TriangularRing.quotientEquiv` gives the ring
of upper triangular matrices on the elements of $R$ modulo the $(0,2)$ ideal.
In `MaterialModuleCat`, monomorphisms are injections and epimorphisms are surjections of the model.
`MaterialModuleCat.abelian` gives the abelian category of material right $R$-modules.
`InternalModule.Complex.shortComplexEquivalence` gives the equivalence between three-term
complexes of material right $R$-modules and material right modules over the triangular ring.
`MaterialModuleCat.lemma_4_2` gives completeness of the cotorsion pair in the localization
under the hypotheses of Lemma 4.2.

`Cotorsion.GBC.theorem_1_1` gives the equivalence of WVP, the tower assertion
for all rings, and the tower assertion for ℤ in every two-sorted model of GBC.
`Cotorsion.GBC.exists_almostFull_graph_functor` gives the graph functor on all
graphs of the model. For the graph functor in Theorem 1.1, `BoundedGraph.category_endomorphismRing`
gives an abelian group whose endomorphism ring is the category ring of countable graphs.
`GroupRepresentation.exists_countable_functor` gives the almost-full functor on countable
graphs, preservation of injections, and the lifting property.
`ModuleFunctor.factors_through_stage` gives the factorization for a countable source.
`ModuleFunctor.countable_source_unique` gives the unique integer combination of graph
homomorphisms for a countable source and an arbitrary target.
In the proof of Theorem 1.1, `InternalPadic.cardinal_continuum` gives $|ℤ₂|=2^{ℵ₀}$ in the model,
and `InternalPadic.approximation` gives an integer representative modulo each $2^n$.
`InternalPadic.transcendental_family_of_continuum` gives a family of continuum size,
with each element transcendental over the subring generated by the preceding elements.
`BoundedGraph.categoryRing_le_continuum` gives the continuum bound for the integral
category ring on countable graphs.
`Cotorsion.theorem_4_1` gives the equivalence with the Grothendieck-category
assertion for rings, modules, and hom sets in the same universe. The
Gabriel–Popescu proof is adapted from Mathlib commit
`0b9779515e12f6c25d12131a542a45e47a219fe3` for the pinned toolchain.

B1 is the set-indexed module construction in the proof. The stages are
`Set.Iic δ` for `δ : Ordinal.{u}`. Right `R`-modules are left `Rᵐᵒᵖ`-modules.
The universes of the ordinals, the ring, and the modules are independent.
The linear equivalence `PzeroEquiv` gives `P 0 ≃ₗ[Rᵐᵒᵖ] A 0`.
At each nonzero limit `λ ≤ δ`, `limitEquiv` is the canonical linear equivalence
from `P λ` to the module of compatible families. The inverse is `glue`.
The theorem `existsUnique_limitLift` gives the universal property of the inverse limit.
The maps in the nonsplitting proof are `f` and `π`.

For all α : Ordinal.{u}, `ordinalTower_continuous` and `ordinalTower_no_section`
give the tower with stages in Type u. `boundedLimitEquiv_toLimit` identifies
each limit map with the map for the restriction to that ordinal.
`theorem_1_1_three_implies_one` gives (3) ⇒ (1) at every universe level $u$.
`CountableGraph.graphFunctor_almostFull` gives Przeździecki's Theorem 3.14
for all graphs with vertex type in $\mathrm{Type}\,u$. The proof gives a group
with the required endomorphism ring over the 2-adic integers and extends the
functor on countable graphs by colimits of countable induced subgraphs.
`FreeAbelianLimit.existsUnique_mapDomain_evaluation` gives preservation of
inverse limits of sets by the free abelian group on countably directed
join-semilattices with a least element (Przeździecki, Lemma 3.13).
`almostFull_of_countable_pairs` gives the reduction to
countable graphs, with the colimit, monomorphism, and factorization hypotheses.
The corner of the integral category ring at X,Y is the free abelian group on
Hom(X,Y). An endomorphism-ring realization gives the required bijection on
the countable graphs. The ring is free over ℤ and has cardinality at most
the continuum. In (1) ⇒ (2), `section_of_reflection` gives the section
from the reflected tower, its identifications through κ+1, and continuity.
`Cotorsion.Wilson.strong_of_weakVopenka` gives
$∀ C, ∃ κ, ∀ β, ∃ j : V → M$ with critical point κ, $V_β ⊆ M$ and agreement on $C$
through β, for the sets and classes at universe $u$.
The proof is Wilson’s Theorem 1.6, *J. Math. Log.* 22 (2022), 2150024,
[doi:10.1142/S0219061321500240](https://doi.org/10.1142/S0219061321500240).
`Material.section_of_successor_strength` gives the section under the successor-height
form of strength. For the implication from WVP to the tower assertion,
`Material.section_of_weakVopenka` gives the rank bound by the local Kunen argument.
`Cotorsion.theorem_1_1` gives the equivalence of the three assertions at every universe $u$,
with towers indexed by all $α : \mathrm{Ordinal}.\{u\}$ and all stages in $\mathrm{Type}\,u$.

B2 and B3 are for arbitrary scalar rings `S`. For right `R`-modules, let `S = Rᵐᵒᵖ`.
In B3, short exactness is injectivity of the kernel inclusion, exactness at
`K (α+1)`, and surjectivity onto `K α`.
-/

#print axioms Cotorsion.InverseSystem.continuous_no_sections
#print axioms Cotorsion.InverseSystem.limitEquiv
#print axioms Cotorsion.InverseSystem.surjective
#print axioms Cotorsion.InverseSystem.continuous_kernels
#print axioms Cotorsion.InverseSystem.kernelLimitEquiv

#print axioms Cotorsion.Triangular.quotientEquiv
#print axioms Cotorsion.Triangular.mem_ker_forgetCorner

#print axioms Cotorsion.Triangular.complexEquivalence
#print axioms Cotorsion.complete_shortComplex_of_cpc
#print axioms Cotorsion.exists_precover_of_cpc
#print axioms Cotorsion.Transfer.shortExact_iff_degreewise
#print axioms Cotorsion.transferAdjunction
#print axioms Cotorsion.Transfer.extension_shortExact
#print axioms Cotorsion.Transfer.cokernel_shortExact
#print axioms Cotorsion.Transfer.left_class
#print axioms Cotorsion.Transfer.right_class
#print axioms Cotorsion.complete_of_precovers

#print axioms Cotorsion.lemma_4_2
#print axioms Cotorsion.cpc_of_grothendieckCPC

#print axioms Cotorsion.theorem_4_1
#print axioms Cotorsion.Forcing.theorem_4_1_forcing
#print axioms Cotorsion.Forcing.exact_at_condition
#print axioms Cotorsion.InverseSystem.ordinalTower_continuous
#print axioms Cotorsion.InverseSystem.ordinalTower_no_section
#print axioms Cotorsion.InverseSystem.boundedLimitEquiv_toLimit
#print axioms Cotorsion.weakVopenka_of_abelianTowerHasSection
#print axioms Cotorsion.FreeAbelianLimit.existsUnique_mapDomain_evaluation
#print axioms Cotorsion.linearize_colimit_bijective
#print axioms Cotorsion.almostFull_of_countable_pairs
#print axioms Cotorsion.CategoryRing.cornerEquiv
#print axioms Cotorsion.CategoryRing.imageFunctor_hom_bijective
#print axioms Cotorsion.CountableGraph.categoryRing_free
#print axioms Cotorsion.CountableGraph.mk_categoryRing_le_continuum
#print axioms Cotorsion.factors_countable_of_lifts
#print axioms Cotorsion.countableStages_jointly_surjective
#print axioms Cotorsion.exists_algebraicIndependent_padicInt
#print axioms Cotorsion.Padic.map_padic_smul
#print axioms Cotorsion.Padic.hom_ext_integer
#print axioms Cotorsion.InverseSystem.section_of_reflection

#print axioms Cotorsion.CornerGroup.exists_endEquiv
#print axioms Cotorsion.CountableGraph.groupFunctor_bijective
#print axioms Cotorsion.CountableGraph.coordinates_map
#print axioms Cotorsion.CountableGraph.extensionIso
#print axioms Cotorsion.CountableGraph.extensionIsColimit
#print axioms Cotorsion.map_injective_of_countable
#print axioms Cotorsion.CountableGraph.graphFunctor_almostFull
#print axioms Cotorsion.theorem_1_1_three_implies_one

#print axioms Cotorsion.RelStructure.toGraphs_bijective
#print axioms Cotorsion.Wilson.Hom.derived
#print axioms Cotorsion.Wilson.Hom.contains_seed
#print axioms Cotorsion.Wilson.strong_of_weakVopenka
#print axioms Cotorsion.InverseSystem.Material.section_of_strongWitness
#print axioms Cotorsion.InverseSystem.Material.section_of_successor_strength

#print axioms Cotorsion.Wilson.strongCardinal_of_weakVopenka
#print axioms Cotorsion.Wilson.exists_jonsson
#print axioms Cotorsion.InverseSystem.Material.section_of_weakVopenka
#print axioms Cotorsion.theorem_1_1

#print axioms Cotorsion.corollary_1_2
#print axioms Cotorsion.theorem_2_1_one_implies_two
#print axioms Cotorsion.theorem_2_1_three_implies_one
#print axioms Cotorsion.theorem_2_1

#print axioms Cotorsion.theorem_3_1
#print axioms Cotorsion.corollary_3_2
#print axioms Cotorsion.corollary_3_2_of_cpc
#print axioms Cotorsion.corollary_A_1
#print axioms Cotorsion.Colorings.proposition_B_1_i
#print axioms Cotorsion.Forcing.sheaf_grothendieck
#print axioms Cotorsion.Forcing.BooleanAction.external_pair
#print axioms Cotorsion.Forcing.DenseModule.action
#print axioms Cotorsion.Forcing.DenseSite.surjective_of_locally_surjective

#print axioms Cotorsion.proposition_B_1
#print axioms Cotorsion.Colorings.proposition_B_1_ii_pid
#print axioms Cotorsion.Colorings.proposition_B_1_ii_isp
#print axioms Cotorsion.Colorings.wvp_iff_cpc_of_forced_pid
#print axioms Cotorsion.Colorings.wvp_iff_cpc_of_forced_isp
#print axioms Cotorsion.Colorings.isp_iff_ISPAt
#print axioms Cotorsion.Colorings.wvp_iff_cpc_of_stronglyCompact

#print axioms Cotorsion.GBC.generated_model
#print axioms Cotorsion.GBC.full_modelWVP_iff
#print axioms Cotorsion.GBC.weakVopenka_iff_all_generated
#print axioms Cotorsion.GBC.full_modelCPC_iff
#print axioms Cotorsion.GBC.cpc_iff_modelCPC_all_generated
#print axioms Cotorsion.GBC.corollary_1_2
#print axioms Cotorsion.GBC.corollary_1_2_all_generated
#print axioms Cotorsion.GBC.theorem_2_1

#print axioms Cotorsion.GBC.Model.classRecursion

#print axioms Cotorsion.GBC.hierarchyClass_mem

#print axioms Cotorsion.GBC.material_uniformization

#print axioms Cotorsion.GBC.Model.class_uniformization

#print axioms Cotorsion.GBC.satisfiesWVP_iff
#print axioms Cotorsion.GBC.satisfiesCPC_iff
#print axioms Cotorsion.GBC.satisfiesCPC_of_full_satisfiesWVP
#print axioms Cotorsion.GBC.InternalModule.nonsplitExtension_choice

#print axioms Cotorsion.GBC.InternalModule.Diagram.exists_limit

#print axioms Cotorsion.GBC.InternalModule.Diagram.limit_choice

#print axioms Cotorsion.GBC.InternalModule.Diagram.ordinalTower
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.successor_exact
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.continuous
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.bonding_surjective

#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.kernelCofiltration
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.cofiltration_step
#print axioms Cotorsion.GBC.InternalModule.Cofiltration.pushouts_exist
#print axioms Cotorsion.GBC.InternalModule.Cofiltration.Pushouts.map_spec
#print axioms Cotorsion.GBC.Model.exists_nontrivial_of_modelWVP
#print axioms Cotorsion.GBC.Model.nontrivial_at_closure_points
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.section_of_projection
#print axioms Cotorsion.GBC.InternalModule.Cofiltration.Pushouts.realizes
#print axioms Cotorsion.GBC.Wilson.restrict_hom
#print axioms Cotorsion.GBC.Wilson.extend_hom
#print axioms Cotorsion.GBC.InternalModule.Cofiltration.orthogonal
#print axioms Cotorsion.GBC.Wilson.Presents.homEquiv
#print axioms Cotorsion.GBC.Wilson.nontrivial_colored_of_modelWVP
#print axioms Cotorsion.GBC.InternalModule.ExactSequence.section_of_retraction
#print axioms Cotorsion.GBC.InternalModule.orthogonal_of_injective
#print axioms Cotorsion.GBC.Model.zorn
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.special_precover_of_section
#print axioms Cotorsion.GBC.InternalModule.special_precovers_of_split_towers
#print axioms Cotorsion.GBC.InternalModule.special_preenvelope_of_precovers
#print axioms Cotorsion.GBC.InternalModule.complete_of_precovers
#print axioms Cotorsion.GBC.satisfiesCPC_internal_iff

#print axioms Cotorsion.GBC.InternalModule.Essential.bound
#print axioms Cotorsion.GBC.InternalModule.essential_quotient
#print axioms Cotorsion.GBC.InternalModule.maximal_essential_extension
#print axioms Cotorsion.GBC.InternalModule.exists_injective_extension
#print axioms Cotorsion.GBC.InternalModule.complete_of_special_precovers
#print axioms Cotorsion.GBC.Wilson.LocalEmbedding.critical_point
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.restriction_hom

#print axioms Cotorsion.GBC.Wilson.RelStructure.presents
#print axioms Cotorsion.GBC.Wilson.RelStructure.extend_hom
#print axioms Cotorsion.GBC.Wilson.RelStructure.restrict_hom
#print axioms Cotorsion.GBC.Wilson.RelStructure.unique_graph

#print axioms Cotorsion.GBC.Wilson.nontrivial_powerHom_of_modelWVP
#print axioms Cotorsion.GBC.Wilson.PowerHom.assignment_ultrafilter
#print axioms Cotorsion.GBC.Wilson.Term.los
#print axioms Cotorsion.GBC.Wilson.Term.diagonal
#print axioms Cotorsion.GBC.Wilson.Term.collapse_seed
#print axioms Cotorsion.GBC.Wilson.Term.stage_contains
#print axioms Cotorsion.GBC.Wilson.Term.stage_cut
#print axioms Cotorsion.GBC.Wilson.AssignmentFilter.moved_in_stage

#print axioms Cotorsion.GBC.Wilson.Term.wellFounded
#print axioms Cotorsion.GBC.Wilson.Term.ultrapower
#print axioms Cotorsion.GBC.Wilson.stage_embedding_of_modelWVP
#print axioms Cotorsion.GBC.Wilson.strength_at_closure_points

#print axioms Cotorsion.GBC.Wilson.TowerHistory.history_subset_image

#print axioms Cotorsion.GBC.Wilson.TowerHistory.fixed_stage

#print axioms Cotorsion.GBC.Wilson.PowerSequence.jonsson

#print axioms Cotorsion.GBC.Wilson.TowerHistory.embedding_of_modelWVP
#print axioms Cotorsion.GBC.Wilson.kunen_bound
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.embedding_at_critical_point
#print axioms Cotorsion.GBC.InternalModule.complete_of_split_towers
#print axioms Cotorsion.GBC.InternalModule.OrdinalSystem.section_of_projection
#print axioms Cotorsion.GBC.InternalModule.OrdinalSystem.projection_law
#print axioms Cotorsion.GBC.InternalModule.OrdinalSystem.Stages.no_section
#print axioms Cotorsion.GBC.InternalModule.OrdinalSystem.continuous_no_sections
#print axioms Cotorsion.GBC.InternalModule.OrdinalSystem.exists_section_of_modelWVP
#print axioms Cotorsion.GBC.InternalModule.Diagram.IsRecursion.exists_section_of_modelWVP
#print axioms Cotorsion.GBC.satisfiesCPC_of_satisfiesWVP
#print axioms Cotorsion.GBC.ReverseGraphSystem.of_not_wvp
#print axioms Cotorsion.GBC.ReverseGraphSystem.increasing_sizes
#print axioms Cotorsion.GBC.InternalModule.GraphModuleFunctor.continuous_no_sections
#print axioms Cotorsion.GBC.InternalInteger.axioms
#print axioms Cotorsion.GBC.exists_precover_of_satisfiesCPC
#print axioms Cotorsion.GBC.InternalModule.cogenerated_pair
#print axioms Cotorsion.GBC.InternalModule.no_precover_of_cardinal
#print axioms Cotorsion.GBC.ReverseGraphSystem.unique_presheaf
#print axioms Cotorsion.GBC.ReverseGraphSystem.restrictElement_mem
#print axioms Cotorsion.GBC.ReverseGraphSystem.restrictElement_id
#print axioms Cotorsion.GBC.ReverseGraphSystem.restrictElement_comp
#print axioms Cotorsion.GBC.BoundedGraph.categoryRing
#print axioms Cotorsion.GBC.BoundedGraph.categoryRing_le_continuum
#print axioms Cotorsion.GBC.InternalInteger.linear_iff_additive
#print axioms Cotorsion.GBC.TwoElementRing.axioms
#print axioms Cotorsion.GBC.BoundedGraph.skeleton
#print axioms Cotorsion.GBC.BoundedGraph.injectiveMonoid
#print axioms Cotorsion.GBC.BoundedGraph.Corner.existsUnique_coefficients
#print axioms Cotorsion.GBC.InternalInteger.two_adically_separated
#print axioms Cotorsion.GBC.BoundedGraph.twoElementAlgebra_ring
#print axioms Cotorsion.GBC.BoundedGraph.injectiveGenerator_mul
#print axioms Cotorsion.GBC.BoundedGraph.injectiveGenerator_mul_zero
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.terminal_generated
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.Hom.linear
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.stage_family
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.injections_family
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.augmentations
#print axioms Cotorsion.GBC.InternalModule.FreeModule.map_injection
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.inclusion_injective
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.augmentation_inclusion
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.vertices_in_module
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.unbounded_modules
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.kernel_sequence
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.kernel_family
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.no_precover_of_splitting
#print axioms Cotorsion.GBC.BoundedGraph.Charts.evaluation
#print axioms Cotorsion.GBC.BoundedGraph.Charts.moduleEvaluation
#print axioms Cotorsion.GBC.BoundedGraph.Charts.existsUnique_from_compatible
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.not_injection_succ
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.injection_onto_of_size
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.product_injection_of_initial
#print axioms Cotorsion.GBC.BoundedGraph.smallSubsets_countably_directed
#print axioms Cotorsion.GBC.BoundedGraph.Charts.stable_support
#print axioms Cotorsion.GBC.BoundedGraph.Charts.support_sections
#print axioms Cotorsion.GBC.BoundedGraph.Charts.support_elements
#print axioms Cotorsion.GBC.BoundedGraph.Charts.glue_presheaf
#print axioms Cotorsion.GBC.BoundedGraph.Charts.presheaf_bijection
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.discrepancy_coloring
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.injection_of_not_finite
#print axioms Cotorsion.GBC.BoundedGraph.Charts.fiber_nonempty
#print axioms Cotorsion.GBC.BoundedGraph.Charts.fiber_difference
#print axioms Cotorsion.GBC.BoundedGraph.Charts.unique_section_iff_fiberFamily
#print axioms Cotorsion.GBC.Wilson.ModelOps.square_injection
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.words_injection
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.hom_injections_kernel_zero
#print axioms Cotorsion.GBC.InternalModule.FreeModule.eq_zero_of_subsingleton_support
#print axioms Cotorsion.GBC.InternalPadic.ring
#print axioms Cotorsion.GBC.InternalPadic.integerHom_injective
#print axioms Cotorsion.GBC.InternalPadic.cardinal_continuum
#print axioms Cotorsion.GBC.InternalPadic.integral_domain
#print axioms Cotorsion.GBC.InternalPadic.approximation
#print axioms Cotorsion.GBC.InternalPadic.separated
#print axioms Cotorsion.GBC.InternalPadic.exists_avoiding_quadratics
#print axioms Cotorsion.GBC.InternalPadic.exists_independent_square
#print axioms Cotorsion.GBC.Wilson.DirectedSet.bounded_of_no_stronglyUnbounded
#print axioms Cotorsion.GBC.Wilson.DirectedSet.InverseSystems.finite_exceptions
#print axioms Cotorsion.GBC.Wilson.DirectedSet.finite_inverse_limit
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.finite_powerSet
#print axioms Cotorsion.GBC.InternalModule.FreeModule.project_commutes
#print axioms Cotorsion.GBC.BoundedGraph.Charts.mask_push
#print axioms Cotorsion.GBC.BoundedGraph.Charts.kernelCoordinates
#print axioms Cotorsion.GBC.BoundedGraph.Charts.coordinate_sections_zero
#print axioms Cotorsion.GBC.BoundedGraph.Charts.Translations.finite_bad
#print axioms Cotorsion.GBC.BoundedGraph.Charts.Translations.section_unique
#print axioms Cotorsion.GBC.BoundedGraph.Charts.Translations.allowed_nonempty
#print axioms Cotorsion.GBC.BoundedGraph.Charts.fiberFamily_of_finite
#print axioms Cotorsion.GBC.InternalPadic.Polynomial.roots_le_degree
#print axioms Cotorsion.GBC.InternalPadic.transcendental_family_of_continuum
#print axioms Cotorsion.GBC.InternalPadic.hom_scale_add
#print axioms Cotorsion.GBC.BoundedGraph.Charts.Translations.affine_section
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.unique_section_of_coloring
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.orthogonal_of_coloring
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.no_precover_of_colorings
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.terminal_cyclic
#print axioms Cotorsion.GBC.BoundedGraph.theorem_2_1
#print axioms Cotorsion.GBC.BoundedGraph.exists_skeleton_theorem_2_1

#print axioms Cotorsion.GBC.BoundedGraph.category_endomorphismRing
#print axioms Cotorsion.GBC.BoundedGraph.ModuleFunctor.factors_through_stage
#print axioms Cotorsion.GBC.BoundedGraph.ModuleFunctor.comparison_natural
#print axioms Cotorsion.GBC.RelationalLanguage.PartialMaps.name
#print axioms Cotorsion.GBC.RelationalLanguage.HomName.interpretation
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.CollapseFamily.unique_thread
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.omegaOne_regular
#print axioms Cotorsion.GBC.Wilson.NaturalNumbers.exists_closed_hull
#print axioms Cotorsion.GBC.Wilson.DirectedSet.InverseSystems.coherent_projections
#print axioms Cotorsion.GBC.Wilson.DirectedSet.InverseSystems.wins_of_section
#print axioms Cotorsion.GBC.Wilson.DirectedSet.InverseSystems.DifferenceSupports.section_or_collapse

#print axioms Cotorsion.GBC.Wilson.DirectedSet.InverseSystems.exists_winning_lift
#print axioms Cotorsion.GBC.Wilson.DirectedSet.InverseSystems.DifferenceSupports.section_or_collapse_of_errors
#print axioms Cotorsion.GBC.BoundedGraph.Charts.section_of_no_collapse_thread
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.thin
#print axioms Cotorsion.GBC.BoundedGraph.GroupRepresentation.almostFull

#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.collapse_thread_eq
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.section_of_reduced_basis
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.exists_chart
#print axioms Cotorsion.GBC.BoundedGraph.GroupRepresentation.exists_countable_functor
#print axioms Cotorsion.GBC.BoundedGraph.ModuleFunctor.bounded_unique_combination

#print axioms Cotorsion.GBC.BoundedGraph.ModuleFunctor.countable_source_unique

#print axioms Cotorsion.GBC.BoundedGraph.Charts.free_limit
#print axioms Cotorsion.GBC.exists_almostFull_graph_functor
#print axioms Cotorsion.GBC.theorem_1_1
#print axioms Cotorsion.GBC.RelationalLanguage.Category.algebra_ring
#print axioms Cotorsion.GBC.RelationalLanguage.Presheaf.kernel_sequence
#print axioms Cotorsion.GBC.RelationalLanguage.Presheaf.inclusion_injective
#print axioms Cotorsion.GBC.RelationalLanguage.Presheaf.augmentation_inclusion
#print axioms Cotorsion.GBC.RelationalLanguage.Presheaf.kernel_class

#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.StageCharts.presentation
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.vertices_in_module
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.not_cpc_of_orthogonal

#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt.affine_unique_section
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt.coordinate_vanishing
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.stage_orthogonal
#print axioms Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.stage_hom_zero
#print axioms Cotorsion.GBC.theorem_3_1

#print axioms Cotorsion.GBC.Ineffable.Data.restriction_hom
#print axioms Cotorsion.GBC.Ineffable.Data.noncanonical
#print axioms Cotorsion.GBC.Ineffable.Data.critical_of_decision
#print axioms Cotorsion.GBC.MaterialIneffable.ListFamily.completelyIneffable
#print axioms Cotorsion.GBC.corollary_3_2
#print axioms Cotorsion.GBC.corollary_3_2_of_cpc

#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.completeGraph_augmentation
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.ring_axioms
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.phi_module
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.module
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.existsUnique_lift
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.post_surjective
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.size_largeSum
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.hom_count
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.universal_map_of_finite_power
#print axioms Cotorsion.GBC.ForcingOrder.BitName.approximation
#print axioms Cotorsion.GBC.FineIdeal.bounded_of_fine
#print axioms Cotorsion.GBC.proposition_B_1_i
#print axioms Cotorsion.GBC.wvp_iff_cpc_of_stronglyCompact
#print axioms Cotorsion.GBC.Wilson.DirectedSet.bounded_subsetsLE_of_pid
#print axioms Cotorsion.GBC.ForcingOrder.atomicEquality_exists
#print axioms Cotorsion.GBC.ForcingOrder.forcesEq_check
#print axioms Cotorsion.GBC.ForcingOrder.forcesMem_check
#print axioms Cotorsion.GBC.ForcingOrder.CheckNames.nice_restriction
#print axioms Cotorsion.GBC.ForcingOrder.Generic.subsetName_truth
#print axioms Cotorsion.GBC.ForcingOrder.CheckNames.ground_cover
#print axioms Cotorsion.GBC.ForcingOrder.Generic.forcing_theorem
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.finite_power_iso
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.represents_row
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.relations_principal
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum.end_rightCoherent
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.absorb
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.resolution_of_summand
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.coherent_test_module
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand.post_fullyFaithful
#print axioms Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand.phi_orthogonal
#print axioms Cotorsion.GBC.BoundedGraph.Presheaf.no_precover_phi
#print axioms Cotorsion.GBC.corollary_A_1
#print axioms Cotorsion.GBC.ForcingOrder.ground_cover_of_forced_function
#print axioms Cotorsion.GBC.ForcingOrder.coloring_descent_of_forces
#print axioms Cotorsion.GBC.InternalModule.TriangularRing.ring_axioms
#print axioms Cotorsion.GBC.InternalModule.TriangularRing.quotientEquiv
#print axioms Cotorsion.GBC.MaterialModuleCat.mono_iff_injective
#print axioms Cotorsion.GBC.MaterialModuleCat.epi_iff_surjective
#print axioms Cotorsion.GBC.InternalModule.Complex.total_module
#print axioms Cotorsion.GBC.ForcingOrder.Generic.class_forcing_theorem
#print axioms Cotorsion.GBC.ForcingOrder.Generic.extension_model
#print axioms Cotorsion.GBC.ForcingOrder.exists_generic_of_countable
#print axioms Cotorsion.GBC.Model.exists_countable_elementary
#print axioms Cotorsion.GBC.ClassHull.IsElementary.forces_iff
#print axioms Cotorsion.GBC.ForcingOrder.Generic.checked_omega
#print axioms Cotorsion.GBC.ForcingOrder.Generic.bounded_of_forces_pid
#print axioms Cotorsion.GBC.ForcingOrder.bounded_of_forces_pid
#print axioms Cotorsion.GBC.proposition_B_1_ii_pid
#print axioms Cotorsion.GBC.proposition_B_1_ii
#print axioms Cotorsion.GBC.proposition_B_1_ii_isp
#print axioms Cotorsion.GBC.wvp_iff_cpc_of_forceable_isp
#print axioms Cotorsion.GBC.MaterialModuleCat.lemma_4_2
#print axioms Cotorsion.GBC.MaterialModuleCat.lemma_4_2_of_classMap
#print axioms Cotorsion.GBC.MaterialModuleCat.exists_essential_injective
#print axioms Cotorsion.GBC.InternalModule.Complex.Hom.exact_iff
#print axioms Cotorsion.GBC.InternalModule.Complex.existsUnique_map
#print axioms Cotorsion.GBC.InternalModule.Complex.Pieces.exists_total_iso
#print axioms Cotorsion.GBC.InternalModule.Complex.shortComplexEquivalence
#print axioms Cotorsion.GBC.MaterialModuleCat.complete_of_cpc
#print axioms Cotorsion.GBC.InternalModule.Complex.Pieces.classOf_mem
#print axioms Cotorsion.GBC.Wilson.ModelOps.hartogs_exists
#print axioms Cotorsion.GBC.ForcingOrder.forces_uncountable
#print axioms Cotorsion.GBC.wvp_iff_cpc_of_forceable_pid
#print axioms Cotorsion.GBC.MaterialModuleCat.abelian
#print axioms Cotorsion.GBC.InternalModule.Complex.complete_shortComplex_of_cpc
