import FrobBridgeStalk
import FrobBridgeLocalLift
import FrobBridgeImmersion

/-! Compare the categorical stalk maps with the quotient open immersion.
For an inducing point map, local lifting is surjectivity on these stalks. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false

namespace Space
variable {X Y : Space} {f : X ⟶ Y}

theorem LocalLift.surjective (h : LocalLift f) (x : X.pts) :
    Function.Surjective (stalkMap f x) := by
  intro a
  obtain ⟨U,hx,s,rfl⟩ := X.rep x a
  obtain ⟨V,hv,i,t,ht⟩ := h U s ⟨x,hx⟩
  refine ⟨Y.germ hv t,?_⟩
  rw [stalkMap_germ,←ht]
  exact X.germ_res i (x := x) hv s

theorem lift_of_surjective (hi : Topology.IsInducing f.pt)
    (hs : ∀ x, Function.Surjective (stalkMap f x)) : LocalLift f := by
  intro U s x
  obtain ⟨a,ha⟩ := hs x.val (X.germ x.property s)
  obtain ⟨V,hv,t,rfl⟩ := Y.rep (f.pt x.val) a
  rw [stalkMap_germ] at ha
  obtain ⟨W,hw,i,j,he⟩ := X.eq_germ x.property (U := U) (V := preimage f.cont V)
    (x := x.val) hv s (f.app V t) ha.symm
  obtain ⟨T,ht,ht'⟩ := hi.isOpen_iff.mp W.isOpen
  let B : Opens Y.pts := ⟨T,ht⟩
  have k : preimage f.cont (B ⊓ V) ≤ W := fun y hy =>
    (Set.ext_iff.mp ht' y).mp hy.1
  refine ⟨B ⊓ V,⟨(Set.ext_iff.mp ht' x.val).mpr hw,hv⟩,k.trans i,Y.res inf_le_right t,?_⟩
  have eq := congrArg (X.res k) he
  rw [X.res_comp,X.res_comp] at eq
  exact eq.trans (f.natural inf_le_right t)

end Space

variable {K R E Q Y ι : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]
    [Field E] [Algebra K E] [TopologicalSpace Y] {U : Set R}
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    (a : P.Cover T) (F : RingedMap P.stalks (openRings K Q U))

theorem immersion_stalk_iff :
    StalkIso F ↔ ∀ x, Function.Bijective (stalkMap (immersion a F) x) := by
  constructor
  · intro h x
    obtain ⟨e,he⟩ := immersion_stalk a F h x
    have eq : stalkMap (immersion a F) x = e.toRingHom :=
      (stalk_exists _ _).unique (stalk_exists _ _).exists.choose_spec he
    rw [eq]
    exact e.bijective
  intro h x
  obtain ⟨u,_,hu⟩ := F.stalk (representatives a.charts a.cover) x
  have eq : stalkMap (immersion a F) x = u.toRingHom :=
    (stalk_exists _ _).unique (stalk_exists _ _).exists.choose_spec
      (fun V hv t => hu V hv (a.equiv V t))
  have hb := h x
  rw [eq] at hb
  exact ⟨AlgEquiv.ofBijective u hb,hu⟩

theorem immersion_lifts (ho : Topology.IsOpenEmbedding F.pt) (hs : StalkIso F) :
    LocalLift (immersion a F) :=
  lift_of_surjective ho.isInducing fun x => ((immersion_stalk_iff a F).mp hs x).2

#print axioms Space.LocalLift.surjective
#print axioms Space.lift_of_surjective
#print axioms immersion_stalk_iff
#print axioms immersion_lifts

end
end FrobBridge
