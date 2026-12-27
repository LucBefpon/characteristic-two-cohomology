import PhaseTwo.ManuscriptLateSpCoordinates

/-! # Theorem 12.6, smoothness of the symplectic group

As in the rank-two model, use one triangular half of the alternating
error. Correcting a lift changes it only by terms in the square-zero
kernel and restores the form without dividing by two.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
variable [CharP K 2] [Algebra K R] [Algebra K S]

theorem lift_matrix (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x*y = 0) (x : Mat n S) :
    ∃ y : Mat n R, Mat.map n p.toRingHom y = x := by
  choose m hm using fun i j => hp (x.val i j)
  let g : M n R := Matrix.of m
  let J := sympJ R n
  let u : M n R →+* M n S := p.toRingHom.mapMatrix
  have hg : u g = x.val := Matrix.ext hm
  have hj : u J = sympJ S n := transport _ _
  let E := g.transpose * J * g - J
  have hE : u E = 0 := by
    change u (g.transpose * J * g - J) = 0
    have ht : u g.transpose = (u g).transpose := rfl
    rw [map_sub,map_mul,map_mul,ht,hg,hj,sub_eq_zero]
    exact x.property
  have hd (i : Letter n) : E i i = 0 := by
    rcases subsingleton_or_nontrivial R with h|h
    · exact Subsingleton.elim _ _
    let := charP_of_injective_algebraMap (algebraMap K R).injective 2
    dsimp only [E,J]
    rw [Matrix.sub_apply,Minors.form_entry]
    have hh : sympJ R n i i = 0 := by simp [sympJ,blockAlt]
    rw [hh,sub_zero]
    exact Finset.sum_eq_zero fun j _ => by rw [mul_comm,CharTwo.add_self_eq_zero]
  have hs : E.transpose = E := by
    simp only [E,J,Matrix.transpose_sub,Matrix.transpose_mul,transpose,Matrix.transpose_transpose,
      Matrix.mul_assoc]
  let a : M n R := Matrix.of fun i j => if i < j then E i j else 0
  have ha : u a = 0 := by
    ext i j
    change p (if i < j then E i j else 0) = 0
    split
    · exact congrArg (fun m => m i j) hE
    exact map_zero _
  have he : a + a.transpose = E := by
    ext i j
    have h : E j i = E i j := congrArg (fun v => v i j) hs
    simp only [a,Matrix.add_apply,Matrix.of_apply,Matrix.transpose_apply]
    rcases lt_trichotomy i j with h'|rfl|h'
    · rw [ite_eq_left h',ite_eq_right (not_lt_of_gt h'),add_zero]
    · simp [hd]
    rw [ite_eq_right (not_lt_of_gt h'),ite_eq_left h',zero_add,h]
  have nil (v w : M n R) (hv : u v = 0) (hw : u w = 0) : v*w = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => hz _ _
      (congrArg (fun m => m i k) hv) (congrArg (fun m => m k j) hw)
  have hta : u a.transpose = 0 := by
    change (u a).transpose = _
    rw [ha,Matrix.transpose_zero]
  have hJ : u (J*a) = 0 := by rw [map_mul,ha,mul_zero]
  have hn := nil (a.transpose*J) E (by rw [map_mul,hta,zero_mul]) hE
  have hn' := nil (E-a.transpose) (J*a) (by rw [map_sub,hE,hta,sub_zero]) hJ
  have h₀ : J * J = 1 := square R n
  let g' := g * (1 - J*a)
  have h' : g'.transpose * J * g' = J := by
    have ht : (1 - J*a).transpose = 1 - a.transpose*J := by
      rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,transpose]
    have h₁ : g'.transpose * J * g' =
        (1 - a.transpose*J) * (J+E) * (1 - J*a) := by
      rw [← ht,show J+E = g.transpose * J * g by dsimp [E]; abel]
      simp only [g',Matrix.transpose_mul,Matrix.mul_assoc]
    have h₂ : (1 - a.transpose*J) * (J+E) = J + (E-a.transpose) := by
      rw [sub_mul,one_mul,mul_add,hn,add_zero,mul_assoc,h₀,mul_one,add_sub_assoc]
    rw [h₁,h₂,mul_sub,mul_one,add_mul,hn',add_zero,← mul_assoc,h₀,one_mul,← he]
    abel
  refine ⟨⟨g',h'⟩,Subtype.ext ?_⟩
  change u g' = _
  dsimp only [g']
  rw [map_mul,hg,map_sub,map_one,hJ,sub_zero,mul_one]

theorem smooth (K : Type) [Field K] [CharP K 2] (n : ℕ) : (group K n).Smooth :=
  (coordinates K n).smooth_iff.mp (fun p hp hz x => lift_matrix p hp hz x)

end
end PhaseTwo.ManuscriptLate.Sp
