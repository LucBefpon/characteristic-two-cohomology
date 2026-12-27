import PhaseTwo.OrbitFieldChainObservedAll

/-! # Every nilpotent of the geometric stabilizer is square zero -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit


def HeightOne (I : Ideal A) : Prop := ∀ a ∈ I.radical, a^2 ∈ I

theorem height_one [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {X : G.AlgebraAction B} {p : B →ₐ[K] K}
    (ho : Observed (X.stabilizer p)) (hf : Full X p) :
    HeightOne (X.schemeStabilizer p).ideal := by
  intro a ha
  rw [X.stabilizer_radical p] at ha
  have ht := ho ha
  change a ∈ Submodule.span A (Set.range fun b : G.rightInvariants (X.stabilizer p) =>
    b.val - algebraMap K A (G.ε b.val)) at ht
  clear ha
  induction ht using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    obtain ⟨c,_,hc⟩ := hf b.val b.property
    rw [AffineGroup.sub_sq K,← map_pow (algebraMap K A),← map_pow,← hc,X.orbit_counit]
    exact Ideal.subset_span (Set.mem_range_self c)
  | zero => rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]; exact Ideal.zero_mem _
  | add a b _ _ ha hb => rw [AffineGroup.add_sq K]; exact Ideal.add_mem _ ha hb
  | smul r a _ ha => rw [smul_eq_mul,mul_pow]; exact Ideal.mul_mem_left _ _ ha

variable {L : Type} [Field L] [Algebra K L]
open Scalar

theorem HeightOne.descend {I : Ideal A} (h : HeightOne (I.map (incl K L A))) : HeightOne I := by
  intro a ha
  apply (Extends.original K L A).map_mem_iff.mp
  rw [map_pow]
  apply h
  obtain ⟨n,hn⟩ := ha
  exact ⟨n,by rw [←map_pow]; exact Ideal.mem_map_of_mem _ hn⟩

theorem height_of_observed [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
    (ho : Observed (Y.stabilizer q)) (hf : Full Y q) :
    HeightOne (X.schemeStabilizer p).ideal := by
  apply HeightOne.descend (K := K) (L := L)
  rw [KernelField.stabilizer_ideal w hw hp]
  exact height_one ho hf

end
end PhaseTwo.OrbitFieldChain
