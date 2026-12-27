import PhaseTwo.ABComplementOpposite

/-! # The connected centralizer contains every fixed point of a regular line -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}


open scoped Pointwise

/-- The product with both opposite contracting radicals meets every
left translate, without a connectedness assumption on the fixed subgroup. -/
theorem meet (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion)
    (he : (ι.point (R := K)).range = T.central ⊤) (hr : T.RegularLine η) (g : G.Point K) :
    let S := (T.rising (-η) : Set (G.Point K)) *
      ((ι.point (R := K)).range : Set (G.Point K)) * (T.rising η : Set (G.Point K))
    ∃ p ∈ S, ∃ q ∈ S, p = g*q := by
  let := red.domain
  let := hc.finite_type
  have hp := ((T.rising_closed (-η)).parametrized.mul hc.image_closed.parametrized).mul
    (T.rising_closed η).parametrized
  obtain ⟨C,rC,aC,fC,z,hz⟩ := hp
  have hi : Function.Injective z.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply Parity.Levi.dense redL red hc he hr
    intro l hl m u hu
    obtain ⟨f,hf⟩ := (hz _).mp ⟨_,⟨l,hl,_,⟨m,rfl⟩,rfl⟩,u,hu,rfl⟩
    change Point.extend f z = l * ι.point m * u at hf
    rw [← hf,Point.extend_eval,ha,map_zero]
  obtain ⟨p,q,h⟩ := Vertex.common_translate hi g
  exact ⟨_,(hz _).mpr ⟨p,rfl⟩,_,(hz _).mpr ⟨q,rfl⟩,h⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem fixed_of_central (h : x ∈ T.central ⊤) (η : Lattice r) : Fixed T η x :=
  fun z => Subgroup.mem_centralizer_iff.mp (T.central_commutes _ h) _ ⟨cocharacter η z,rfl⟩

theorem fixed_regular (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion)
    (he : (ι.point (R := K)).range = T.central ⊤) (hr : T.RegularLine η) (g : G.Point K) :
    g ∈ (ι.point (R := K)).range ↔ Fixed T η g := by
  refine ⟨fun h => fixed_of_central (he ▸ h) _,fun hg => ?_⟩
  obtain ⟨_,⟨_,⟨u₁,h₁,l,hl,rfl⟩,v₁,k₁,rfl⟩,_,⟨_,⟨u₂,h₂,m,hm,rfl⟩,v₂,k₂,rfl⟩,hz⟩ :=
    meet redL red hc he hr g
  have hl' := fixed_of_central (T := T) (x := l) (he ▸ hl) (-η)
  have hm' := fixed_of_central (T := T) (x := m) (he ▸ hm) (-η)
  have ht := hg.neg.compare hl' hm' h₁ h₂ (by rw [neg_neg];exact k₁)
    (by rw [neg_neg];exact k₂) hz
  rw [ht]
  exact (ι.point (R := K)).range.mul_mem hl ((ι.point (R := K)).range.inv_mem hm)

end
end PhaseTwo.ABComplement
