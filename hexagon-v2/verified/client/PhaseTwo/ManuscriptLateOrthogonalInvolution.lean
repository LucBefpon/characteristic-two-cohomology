import PhaseTwo.ManuscriptLateOrthogonalForm

/-! # Theorem 12.6, a vanishing polynomial for orthogonal involutions -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
variable [CharP K 2]

theorem polar_self (x : Space n K) : polar x x = 0 := by
  rw [polar_half,CharTwo.add_self_eq_zero]

structure Isotropic (N : Form n K) (w : Space n K) : Prop where
  selfAdjoint : ∀ a b, N b (mate a) = N a (mate b)
  rows : ∀ a b, polar (N a) (N b) = 0
  radical : ∀ a, dot w (N a) = 0
  diagonal : ∀ a, quad (N a) = N a (mate a) + (w a)^2

theorem isotropic_corrected {N : Form n K} {w : Space n K} (h : Isotropic N w) :
    ∀ a b, polar (corrected N w a) (corrected N w b) = 0 := by
  have hl (i : Slot n) : leading N i = dual (N i) := funext fun j => h.selfAdjoint i j
  have hh (x : Space n K) (hx : ∀ i, polar (leading N i) x = 0)
      (hw : polar w x = 0) (i : Slot n) : polar (corrected N w i) x = 0 := by
    rw [corrected_row]
    simp only [polar_add,polar_sum,polar_smul,hx,hw,mul_zero,Finset.sum_const_zero,add_zero]
  have he (i : Slot n) : polar w (leading N i) = 0 := by rw [hl,← dot_eq,h.radical]
  intro a b
  apply hh
  · intro i
    rw [polar_symm]
    exact hh _ (fun j => by rw [hl,hl,polar_dual,h.rows]) (he _) _
  rw [polar_symm]
  exact hh _ (fun i => (polar_symm _ _).trans (he i)) (polar_self _) _

theorem alternating_corrected {N : Form n K} {w : Space n K} (h : Isotropic N w) :
    Alternating (corrected N w) := by
  constructor
  · intro a b
    have he := h.rows a b
    rw [polar_half,← CharTwo.sub_eq_add,sub_eq_zero] at he
    unfold corrected
    rw [h.selfAdjoint,he,mul_comm (w a)]
  intro a
  change N a (mate a) + quad (N a) + w a * w a = 0
  rw [h.diagonal,← add_assoc,CharTwo.add_self_eq_zero,zero_add,pow_two,CharTwo.add_self_eq_zero]

abbrev Operator (n : ℕ) (K : Type) [Field K] := Module.End K (Space n K)

def displacement (T : Operator n K) : Form n K := fun a => T (vec K a) + vec K a

theorem orthogonal_zero (T : Operator n K) (w : Space n K)
    (hi : ∀ x, T (T x) = x) (hp : ∀ x y, polar (T x) (T y) = polar x y)
    (hq : ∀ x, quad (T x) = quad x + (dot w x)^2) :
    contraction (corrected (displacement T) w) = 0 := by
  suffices h : Isotropic (displacement T) w from
    contraction_zero (alternating_corrected h) (isotropic_corrected h)
  have had (x y : Space n K) : polar (T x) y = polar x (T y) := by
    rw [← hp x (T y),hi]
  have ht (x y : Space n K) : polar (T x + x) y = polar x (T y + y) := by
    rw [polar_add,had,polar_symm x (T y+y),polar_add,polar_symm (T y) x,polar_symm y x]
  have hn (x : Space n K) : T (T x + x) = T x + x := by rw [map_add,hi,add_comm]
  constructor
  · intro a b
    unfold displacement
    rw [← polar_vec (T (vec K b) + vec K b) a,← polar_vec (T (vec K a) + vec K a) b,← ht,polar_symm]
  · intro a b
    unfold displacement
    rw [ht,hn]
    simp [polar,CharTwo.add_self_eq_zero]
  · intro a
    have h := hq (T (vec K a) + vec K a)
    rw [hn,eq_comm,add_eq_left] at h
    exact sq_eq_zero_iff.mp h
  intro a
  unfold displacement
  rw [quad_add,hq,dot_vec,polar_symm,← polar_vec (T (vec K a) + vec K a) a]
  have h : polar (vec K a) (T (vec K a) + vec K a) = polar (vec K a) (T (vec K a)) := by
    rw [polar_symm,polar_add,polar_self,add_zero,polar_symm]
  rw [h,add_right_comm _ ((w a)^2),CharTwo.add_self_eq_zero,zero_add,add_comm]

end
end PhaseTwo.ManuscriptLate.Orthogonal
