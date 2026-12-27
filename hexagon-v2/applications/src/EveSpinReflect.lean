import EveSpinPath

/-! Compare rank-one representatives with their normalized negative
parameters on the top and middle weight spaces. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] {a : J.P} {u : Fin n → J.P} {i j : Index n alt}

omit [CharP K 2] [IsAlgClosed K] in
theorem row_identity {M : End n alt K} (h : ∀ k, M i k = (1 : End n alt K) i k)
    (N : End n alt K) (j : Index n alt) : (M*N) i j = N i j := by
  rw [Matrix.mul_apply]
  simp only [h,← Matrix.mul_apply,one_mul]

omit [CharP K 2] [IsAlgClosed K] in
theorem col_identity {M : End n alt K} (h : ∀ k, M k j = (1 : End n alt K) k j)
    (N : End n alt K) (i : Index n alt) : (N*M) i j = N i j := by
  rw [Matrix.mul_apply]
  simp only [h,← Matrix.mul_apply,mul_one]

theorem Slots.differential_level (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hne : project π p.minus.vector i j ≠ 0) :
    level o u (d.coroot a) i = -2 + level o u (d.coroot a) j := by
  rw [← first_coeffPath] at hne
  have hh := h.coeff_level p.minus (d.coroot a) hne
  rw [neg_pair,(d.reflection a ha).1] at hh
  omega

theorem Slots.extreme (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hi : ∀ k, level o u (d.coroot a) i ≤ level o u (d.coroot a) (k : Index n alt))
    (hj : ∀ k, level o u (d.coroot a) (k : Index n alt) ≤ level o u (d.coroot a) j) :
    R π p.n i j = R π (p.minus.u 1) i j := by
  have hlo (k : Index n alt) :
      R π (p.plus.u 1) i k = (1 : End n alt K) i k := by
    apply h.constant_entry p.plus (d.coroot a)
    intro m hm
    rw [(d.reflection a ha).1]
    have := hi k
    omega
  have hhi (k : Index n alt) :
      R π (p.plus.u 1) k j = (1 : End n alt K) k j := by
    apply h.constant_entry p.plus (d.coroot a)
    intro m hm
    rw [(d.reflection a ha).1]
    have := hj k
    omega
  rw [p.representative,R_mul,R_mul,col_identity hhi,row_identity hlo]

theorem Slots.middle (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hl : ∀ k : Index n alt, -2 ≤ level o u (d.coroot a) k)
    (hj : level o u (d.coroot a) j = 0)
    (hz : ∀ k, project π p.minus.vector k j = 0) (i : Index n alt) :
    R π p.n i j = (1 : End n alt K) i j := by
  by_cases hi : level o u (d.coroot a) i = 0
  · have hh (k : Index n alt) :
        R π (p.minus.u 1) k j = (1 : End n alt K) k j := by
      rw [h.linear_entry p.minus (d.coroot a) ?_,hz,add_zero]
      intro m hm
      rw [neg_pair,(d.reflection a ha).1,hj]
      have := hl k
      omega
    have he : p.plus.u 1 = p.minus.u 1 * p.n * p.minus.u 1 := by
      rw [← Root.q_one p,Root.q_symm p ha,← mul_assoc,← mul_assoc,← p.minus.add,
        CharTwo.add_self_eq_zero,p.minus.zero,one_mul,mul_assoc,← p.minus.add,
        CharTwo.add_self_eq_zero,p.minus.zero,mul_one]
    have hp : R π (p.plus.u 1) i j = (1 : End n alt K) i j := by
      apply h.constant_entry p.plus (d.coroot a)
      intro m hm
      rw [hi,hj,(d.reflection a ha).1]
      omega
    rw [he,R_mul,R_mul,col_identity hh] at hp
    apply Eq.trans _ hp
    conv_lhs => rw [← one_mul (R π p.n)]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : R π p.n k j = 0
    · rw [hk,mul_zero,mul_zero]
    congr 1
    symm
    apply h.constant_entry p.minus (d.coroot a)
    intro m hm
    rw [hi,h.reflection_level p ha hk,hj,neg_pair,(d.reflection a ha).1]
    omega
  have hij : i ≠ j := fun e => hi (e ▸ hj)
  rw [Matrix.one_apply,ite_eq_right hij]
  by_contra hn
  exact hi (by rw [h.reflection_level p ha hn,hj,neg_zero])

theorem Slots.top_one (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hl : ∀ k : Index n alt, -1 ≤ level o u (d.coroot a) k ∧ level o u (d.coroot a) k ≤ 1)
    (hj : level o u (d.coroot a) j = 1) (i : Index n alt) :
    R π p.n i j = project π p.minus.vector i j := by
  by_cases hi : level o u (d.coroot a) i = -1
  · have hij : i ≠ j := by rintro rfl; omega
    rw [h.extreme p ha (fun k => hi ▸ (hl k).1) (fun k => hj ▸ (hl k).2),
      h.linear_entry p.minus (d.coroot a) ?_,Matrix.one_apply,ite_eq_right hij,zero_add]
    intro m hm
    rw [hi,hj,neg_pair,(d.reflection a ha).1]
    omega
  have hn : R π p.n i j = 0 := by
    by_contra hn
    exact hi (by rw [h.reflection_level p ha hn,hj])
  rw [hn]
  symm
  by_contra hw
  have := h.differential_level p ha hw
  omega

theorem Slots.top_two (h : Slots π J.T o u) (p : d.Root a) (ha : a ∈ d.roots)
    (hl : ∀ k : Index n alt, -2 ≤ level o u (d.coroot a) k ∧ level o u (d.coroot a) k ≤ 2)
    (hj : level o u (d.coroot a) j = 2) (i : Index n alt) :
    R π (p.minus.u 1) i j =
      (1 : End n alt K) i j + project π p.minus.vector i j + R π p.n i j := by
  by_cases hi : level o u (d.coroot a) i = -2
  · have hij : i ≠ j := by rintro rfl; omega
    have hw : project π p.minus.vector i j = 0 := by
      by_contra hw
      have := h.differential_level p ha hw
      omega
    rw [h.extreme p ha (fun k => hi ▸ (hl k).1) (fun k => hj ▸ (hl k).2),
      Matrix.one_apply,ite_eq_right hij,hw,zero_add,zero_add]
  have hn : R π p.n i j = 0 := by
    by_contra hn
    exact hi (by rw [h.reflection_level p ha hn,hj])
  rw [hn,add_zero]
  apply h.linear_entry p.minus (d.coroot a)
  intro m hm
  rw [hj,neg_pair,(d.reflection a ha).1]
  have := (hl i).1
  omega

omit [IsAlgClosed K] in
theorem representative_back (π : G.Hom (special K n alt)) (p : d.Root a) {v z : Space n alt K}
    (he : (R π p.n).mulVec v = z) : (R π p.n).mulVec z = v := by
  rw [← he,Matrix.mulVec_mulVec,← R_mul,Root.n_sq p,R_one,
    Matrix.one_mulVec]

#print axioms Slots.extreme
#print axioms Slots.middle
#print axioms Slots.top_one
#print axioms Slots.top_two
#print axioms representative_back
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
