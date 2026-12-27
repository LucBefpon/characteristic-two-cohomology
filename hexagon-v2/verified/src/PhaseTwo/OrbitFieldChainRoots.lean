import PhaseTwo.OrbitFieldChainDetect
import PhaseTwo.OrbitFieldChainBase
import PhaseTwo.OrbitImage

/-! # Infinitesimal invariants as contractions of actual geometric invariant squares -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar
variable [IsAlgClosed L] [Algebra.FiniteType K A] [CharP K 2] [CharP L 2]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
include hw hp


theorem right_roots (s : G.Smooth) (a : A) :
    a ∈ redRight X p ⊓ squares K A ↔ (1:L) ⊗ₜ[K] a ∈ squareSet (Y.reducedRight q) := by
  let H := G.extendField L
  rw [Y.reducedRight_eq q (H.separating_of_smooth (s.extendField L))]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨z,hz⟩ := (squares_iff (L := L) a).mp hb
    have hi := (right_geometric w hw hp s a).mp ha
    refine ⟨z,?_,hz⟩
    let := H.coordinate_char
    let := Smooth.reduced (G := H) (s.extendField L)
    intro g hg
    apply frobenius_inj (L ⊗[K] A) 2
    change H.rightPull g z ^ 2 = z ^ 2
    rw [← map_pow,hz]
    exact hi g hg
  rintro ⟨z,hz,hb⟩
  refine ⟨(right_geometric w hw hp s a).mpr ?_,square_of_root hb⟩
  rw [← hb]
  exact Subalgebra.pow_mem _ hz _

theorem right_lower (s : G.Smooth) (h : Full Y q) : redRight X p ⊓ squares K A ≤ invariant X p := by
  intro a ha
  have hr := (right_roots w hw hp s a).mp ha
  rw [Y.reducedRight_eq q ((G.extendField L).separating_of_smooth (s.extendField L))] at hr
  obtain ⟨z,hz,hb⟩ := hr
  obtain ⟨c,_,hc⟩ := h z hz
  obtain ⟨b,hb'⟩ := w.range_descend (Extends.original K L A) (X.orbitAt p) (Y.orbitAt q)
    (KernelField.orbit_apply w hw hp) (x := c) (c := a) (hc.trans hb)
  rw [intersection X p s,image_eq]
  exact ⟨⟨b,hb'⟩,ha.2⟩

theorem geometric_square (s : G.Smooth) (h : Full Y q) (a : A) :
    a ∈ invariant X p ↔ (1:L) ⊗ₜ[K] a ∈ squareSet (Y.reducedRight q) := by
  rw [← right_roots w hw hp s]
  exact ⟨fun ha => ⟨full_le X p (image_le X p (invariant_le X p ha)),invariant_square X p s ha⟩,
    fun ha => right_lower w hw hp s h ha⟩

end
end PhaseTwo.OrbitFieldChain
