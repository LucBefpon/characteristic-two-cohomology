import SpinFinal

/-!
# Determinant, the radical and the split special component in characteristic two
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford
variable {i j : Fin n} {b c : Bool}

attribute [local instance] SpinComparison.finite
variable [CharP K 2]

theorem det_field {g : End n alt K} (h : SO.Orthogonal g) : g.det = 1 := by
  have hs := congrArg Matrix.det (equations_of_preserves h.1).symp
  rw [gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm,← sq] at hs
  have hu := Matrix.isUnit_det_of_left_inverse (Sp.square K n)
  have hd : (block g).det ^ 2 = 1 := hu.mul_right_cancel (hs.trans (one_mul _).symm)
  have ha : (block g).det = 1 := frobenius_inj K 2 (hd.trans (one_pow _).symm)
  calc
    g.det = (SO.lift alt (block g) (row g)).det := congrArg Matrix.det (recover h.1.fixed).symm
    _ = 1 := by rw [SO.lift,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,ha,mul_one]

variable [IsAlgClosed K] (K)

/- Smoothness permits passing the determinant identity to nonreduced tests. -/
include K in
theorem det_one {g : End n alt R} (h : SO.Orthogonal g) : g.det = 1 := by
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) _).mpr h
  let H := ambient K n alt
  let D := (matrix H.generic).det
  have he (T : Type) [CommRing T] [Algebra K T] (x : H.Point T) :
      x.eval D = (matrix x).det := RingHom.map_det x.eval.toRingHom _
  have hd : D = 1 := by
    apply H.separating_of_smooth (smooth K n alt)
    intro x
    rw [he,det_field (matrix_orthogonal x),map_one]
  rw [← he,hd,map_one]

include K in
theorem odd_component {g : End n false R} (h : SO.Orthogonal g) : SpecialTest K g := by
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) _).mpr h
  apply (matrix_criterion K _).mp
  suffices InSubgroup (component (ambient K n false)) y by
    obtain ⟨x,rfl⟩ := (Hull.points _ _).mpr this
    exact ⟨x,rfl⟩
  intro b hb
  have he : b = 0 := by
    apply (ambient K n false).separating_of_smooth (smooth K n false)
    intro x
    rw [map_zero]
    apply hb x
    apply (component_iff _).mpr
    obtain ⟨P,hP⟩ := (Clifford.factor (matrix_orthogonal x)).realizer
    exact hP.special (by simp)
  rw [he,map_zero]

/- Over a ring with nilpotents preservation of q alone does not force an
odd-dimensional isometry to act trivially on the radical. -/
omit [CharP K 2] [IsAlgClosed K] in
theorem radical_multiplier [CharP R 2] {g : End n false R} (hd : g.det = 1)
    (hq : ∀ x, form (g.mulVec x) = form x) :
    ∃ a : R, a^2 = 1 ∧ SO.Orthogonal (a • g) := by
  let t : Tail false := ⟨0,by decide⟩
  let z := Z R n t
  let a := (g.mulVec z) (.inr t)
  have hu : IsUnit g.det := hd.symm ▸ isUnit_one
  have hp (v : Space n false R) : B v (g.mulVec z) = 0 := by
    let y := g⁻¹.mulVec v
    have h := hq (y+z)
    rw [Matrix.mulVec_add,q_add,q_add,hq,hq] at h
    have hy : g.mulVec y = v := by rw [show y = _ from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
    have he := add_left_cancel h
    rwa [hy,B_comm y z,B_Z] at he
  have hz : g.mulVec z = a • z := by
    funext i
    rcases i with i|u
    · rcases Minors.letter i with hi|hi
      · rw [hi,← B_F (g.mulVec z),hp]; simp [z,Z]
      rw [hi,← B_E (g.mulVec z),hp]; simp [z,Z]
    rw [show u = t from Subsingleton.elim (α := Fin 1) _ _]
    simp [a,z,Z]
  have ha : a^2 = 1 := by
    have h := hq z
    rw [hz,SO.form_smul,show form z = 1 from q_Z t,mul_one] at h
    exact h
  refine ⟨a,ha,(equations_of_preserves ?_).orthogonal⟩
  constructor
  · intro i u
    have he : (a • g).mulVec z = z := by
      rw [Matrix.smul_mulVec,hz,smul_smul,← sq,ha,one_smul]
    rw [show u = t from Subsingleton.elim (α := Fin 1) _ _]
    unfold z Z at he
    rw [Matrix.mulVec_single_one] at he
    exact (congrFun he i).trans (by simp [Pi.single_apply,Matrix.one_apply])
  intro x
  rw [Matrix.smul_mulVec,SO.form_smul,ha,one_mul,hq]

theorem odd_criterion (g : End n false R) :
    (∃ x : (special K n false).Point R, toMatrix x = g) ↔
      g.det = 1 ∧ ∀ v, form (g.mulVec v) = form v := by
  rw [matrix_criterion]
  refine ⟨fun h => ⟨det_one K h.1,h.1.1.norm⟩,?_⟩
  rintro ⟨hd,hq⟩
  rcases subsingleton_or_nontrivial R with _|_
  · rw [Subsingleton.elim g 1]
    exact (matrix_criterion K _).mp ⟨1,map_one _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  obtain ⟨a,ha,h⟩ := radical_multiplier hd hq
  have ht := det_one K h
  rw [Matrix.det_smul,hd,mul_one,show Fintype.card (Index n false) = 2*n+1 by
    change Fintype.card (Fin (2*n) ⊕ Fin 1) = _
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin],pow_succ,pow_mul,ha,one_pow,one_mul] at ht
  rw [ht,one_smul] at h
  exact odd_component K h

#print axioms det_one
#print axioms odd_component
#print axioms odd_criterion

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
