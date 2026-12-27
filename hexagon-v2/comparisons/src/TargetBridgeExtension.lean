import TargetBridgeInputs
import QuotAtlasExtension

/-! Apply the existing theorem to the actual immersion. The square is
on the original sections of the target, and uses the original pullback
followed by the checked localization-to-atlas comparison of its source. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open Char2Atlas QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000

variable {K R A Y D Q : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]
    {U : Set R} (i : Hom (openSpec K (zariski U)) P)

theorem pulls_original (g : Generic P) (h : LocallyFT P) (ψ : g.sheaf.FMap)
    (σ : Operator (openRings K Q U) 1) :
    PullsOperator (g.cover h) (i.toRinged Q g h) ψ σ ↔
      ∀ (V : Opens Y) (s : P.obj V),
        i.onSections Q V (ψ.app V s) = σ.app (preimage i.cont V) (i.onSections Q V s) := by
  constructor
  · intro hψ V s
    exact (i.toRinged_app Q g h V (ψ.app V s)).symm.trans
      ((hψ V s).trans (congrArg (σ.app (preimage i.cont V)) (i.toRinged_app Q g h V s)))
  · intro hψ V s
    exact (i.toRinged_app Q g h V _).trans
      ((hψ V s).trans (congrArg (σ.app (preimage i.cont V)) (i.toRinged_app Q g h V s).symm))

variable [∀ y, IsIntegrallyClosed (P.stalk y)] [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {C : R →+ R} {H : Further X}
    {b : Binary P (Spec K A) M} {a : Hom M P} (aff : AffineOpens P)

theorem AffineOpens.extend (hs : Separated P) {i : Hom (openSpec K (zariski (OrbitOpen.charts j))) P}
    (hi : i.IsOpenImmersion) (he : Equivariant X b a i)
    (up : Embeddings red d X j C H) (σ : Operator (openRings K Q (OrbitOpen.charts j)) 1)
    (hσ : ∀ r, σ.app ⊤ (openCoord K Q (OrbitOpen.charts j) r) = openCoord K Q (OrbitOpen.charts j) (C r)) :
    let h := aff.locally
    let g := h.generic
    ∃ ψ : g.sheaf.FMap,
      (∀ (V : Opens Y) (s : P.obj V), i.onSections Q V (ψ.app V s) =
        σ.app (preimage i.cont V) (i.onSections Q V s)) ∧
      (∀ ψ' : g.sheaf.FMap, (∀ (V : Opens Y) (s : P.obj V), i.onSections Q V (ψ'.app V s) =
        σ.app (preimage i.cont V) (i.onSections Q V s)) → ψ' = ψ) ∧
      ∀ (V : Opens Y) (s : P.obj V), ψ.app V (s^2) = s := by
  intro h g
  let c := g.cover h
  let F := i.toRinged Q g h
  let := local_of_cover c.charts c.cover
  let := productDomain red g.E
  let : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
  obtain ⟨emb,iso,_,sep,pull,pts⟩ := aff.inputs Q red hs hi he
  obtain ⟨ψ,sq,uniq,ret⟩ := up.at_immersion σ hσ c F emb iso sep
    (fun t => (g.onProduct h b a t).pt) pull pts
  exact ⟨ψ,(pulls_original i g h ψ σ).mp sq,
    fun ψ' e => uniq ψ' ((pulls_original i g h ψ' σ).mpr e),ret⟩

#print axioms pulls_original
#print axioms AffineOpens.extend

end
end TargetBridge
