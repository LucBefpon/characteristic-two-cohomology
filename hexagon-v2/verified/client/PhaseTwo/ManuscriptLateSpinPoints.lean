import PhaseTwo.ManuscriptLateSpinMatrix

/-! # Corollaries 12.4 and 12.5, exact equations and surjectivity over the orthogonal locus -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}

theorem square_iff (x : G.lie) :
    G.rsq x = 0 ↔ M.op x ^ 2 = 0 ∧ M.t x ^ 2 = Spin.quadratic (M.matrix x) (M.row x) := by
  rw [op,SO.square_test (M.alt_P x) (M.alt_v x),← M.mat_square,← M.row_square,
    M.entry_Q,← sub_eq_zero (a := M.t x ^ 2),CharTwo.sub_eq_add,← M.t_square]
  constructor
  · intro h
    rw [h,map_zero]
    exact ⟨⟨funext fun _ => by simp [row,v],Matrix.ext fun _ _ => by simp [matrix,P]⟩,rfl⟩
  rintro ⟨⟨hv,hp⟩,ht⟩
  apply M.detect _ _ ht
  · intro a b
    rw [← M.mat_place,hp,Matrix.zero_apply]
  intro a
  rw [← M.row_place,hv,Pi.zero_apply]

omit [IsAlgClosed K] in
theorem trace_zero (ha : Pf.Alternating p) (hv : alt = true → w = 0)
    (hs : SO.operator alt p w ^ 2 = 0) : ∑ i, p (Minors.e i) (Minors.f i) = 0 := by
  have h := Pf.paired_sum ha
  rw [((SO.square_test ha hv).mp hs).2,Pf.first ha] at h
  simp only [Matrix.zero_apply,Finset.sum_const_zero] at h
  exact eq_zero_of_mul_self_eq_zero h.symm

theorem lift (ha : Pf.Alternating p) (hv : alt = true → w = 0)
    (hs : SO.operator alt p w ^ 2 = 0) {t : K} (ht : t^2 = Spin.quadratic p w) :
    ∃ x, M.matrix x = p ∧ M.row x = w ∧ M.t x = t ∧ G.rsq x = 0 := by
  let q : Form n K := fun a b => p (Sp.place a) (Sp.place b)
  have hq : Alternating q := ⟨fun _ _ => ha.symm _ _,fun _ => ha.diag _⟩
  obtain ⟨x,hp,hw,hx⟩ := M.realize q hq (trace_zero ha hv hs) (w ∘ Sp.place)
    (fun h => by rw [hv h];rfl) t
  have hm : M.matrix x = p := by
    ext i j
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
    obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 j
    rw [M.mat_place,hp]
  have hl : M.row x = w := by
    funext i
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
    rw [M.row_place,hw]
    rfl
  refine ⟨x,hm,hl,hx,?_⟩
  rw [M.square_iff,op,hm,hl,hx]
  exact ⟨hs,ht⟩

def On (r : ℕ) (x : G.lie) := G.rsq x = 0 ∧ (M.op x).rank ≤ r

theorem projects (hx : M.On r x) : SO.RankPoint r alt (M.matrix x) (M.row x) :=
  ⟨M.alt_P x,M.alt_v x,((M.square_iff x).mp hx.1).1,hx.2⟩

theorem project_onto (h : SO.RankPoint r alt p w) :
    ∃ x, M.On r x ∧ M.matrix x = p ∧ M.row x = w := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (Spin.quadratic p w) (by decide : 0 < 2)
  obtain ⟨x,hp,hw,_,hx⟩ := M.lift h.1 h.2.1 h.2.2.1 ht
  exact ⟨x,⟨hx,by rw [op,hp,hw];exact h.2.2.2⟩,hp,hw⟩

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
