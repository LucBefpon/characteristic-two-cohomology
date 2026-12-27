import PhaseTwo.OrbitGroundFaceSupport
import PhaseTwo.OrbitGroundFaceRows
import PhaseTwo.HeightCartanBase

/-! # Transport the two support tests from split coordinates to a tensor product -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open WeightBlock GroundSection CharTwo.AffineGroup HeightField CohomologyHeight


theorem supports_of_tensor [Add I]
    {B C : Type} [CommRing B] [Algebra E B] [CommRing C] [Algebra E C]
    {j : S →+* C} (w : Scalar.Extends K E j)
    (u : E ⊗[K] R → B) (g : B →ₐ[E] C)
    (h : ∀ z, g (u z) = w.equiv (extendMap E f z))
    (Z : I → B → Prop) (hz : ∀ i z, Z i (u z) ↔ s.pr i z = 0)
    {V : ℕ → Submodule K S} {W : ℕ → Submodule E C}
    (hv : ∀ q, extendSpace w (V q) = W q)
    {δ : I → ℤ} {d : I → ℕ} (hd : ∀ i q, d i = q ↔ δ i = q)
    (hr : ∀ a, (g a = 0 ↔ ∀ i ∈ P, Z i a) ∧
      (∀ q : ℕ, g a ∈ W q ↔ ∀ i ∈ P, δ i ≠ q → Z i a))
    (ho : ∀ i ∉ P, s.pr i 1 = 0) (ha : ∀ i ∈ P, ∀ k ∈ P, i+k ∈ P) :
    Supports s f P V d := by
  refine ⟨fun z => ?_,fun q z => ?_,ho,ha⟩
  · have he := (hr (u z)).1
    rw [h,map_eq_zero_iff _ w.equiv.injective] at he
    exact he.trans (forall_congr' fun i => forall_congr' fun _ => hz i z)
  have he := (hr (u z)).2 q
  rw [h,mem_tensor w (hv q)] at he
  exact he.trans (forall_congr' fun i => forall_congr' fun _ =>
    imp_congr (not_congr (hd i q).symm) (hz i z))

variable {A L : Type} [CommRing A] [Algebra K A] [CharP K 2]
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {G : AffineGroup K A} {F : (G.extendField L).Flag} {d : F.Data}
    {X : G.frobeniusTwist.AlgebraAction R}
    {U : ℤ → Submodule K R} {D : ℕ → Submodule K R}

theorem project_unit (p : GroundSection.Isomorphism d X U D)
    (i : d.Λ) (hi : i ≠ 0) : project p i 1 = 0 := by
  rw [project_zero,map_one,read_apply,Subalgebra.coe_one,AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hi]

end
end PhaseTwo.OrbitGroundFace
