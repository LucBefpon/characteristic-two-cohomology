import PhaseTwo.ManuscriptLateOrthogonalTables

/-! # Corollaries 12.4 and 12.5, lengths and angles of the vector weights -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}

structure Diagram (d : F.Data) (n : ℕ) (alt : Bool) extends Chain d n where
  B : alt = false → toChain.EndB
  D : alt = true → toChain.EndD
  coords : Function.Bijective (restriction d)

namespace Diagram
variable (c : Diagram d n alt)

abbrev endNode := c.s (last c.size)

theorem weight_mate (a : Slot n) : c.weight (mate a) = -c.weight a := by
  obtain ⟨i,_|_⟩ := a <;> simp [mate,Chain.weight]

theorem weight_ne (a : Slot n) : c.weight a ≠ 0 := by
  intro ha
  exact c.twice a (by rw [ha,neg_zero,zero_add])

variable [Infinite K]

def length := d.metric (c.u (last c.size)) (c.u (last c.size))

theorem positive_length : 0 < c.length := d.metric_pos (c.nonzero _)

theorem norm (i : Fin n) : d.metric (c.u i) (c.u i) = c.length := by
  refine down_all (P := fun j => d.metric (c.u j) (c.u j) = c.length) c.size rfl ?_ i
  intro i j hij ih
  have h := d.metric_pair (node_root (c.s i)) (c.u i)
  have k := d.metric_pair (node_root (c.s i)) (c.u j)
  rw [c.pair_first hij,c.root _ _ hij,metric_sub_right _ (c.u i)] at h
  rw [c.pair_next hij,c.root _ _ hij,metric_sub_right _ (c.u j),d.metric_symm (c.u j) (c.u i)] at k
  omega

theorem away {i j l : Fin n} (h : i.val+1 = j.val) (hi : l ≠ i) (hj : l ≠ j) :
    d.metric (c.u l) (c.u i) = d.metric (c.u l) (c.u j) := by
  have he := d.metric_pair (node_root (c.s i)) (c.u l)
  rw [c.eval i j h,ite_eq_right hi,ite_eq_right hj,sub_zero,zero_mul,c.root _ _ h,
    metric_sub_right] at he
  omega

theorem row (i j : Fin n) (h : i < j) :
    d.metric (c.u i) (c.u j) = d.metric (c.u i) (c.u (last c.size)) := by
  refine down_all (P := fun k => i < k →
    d.metric (c.u i) (c.u k) = d.metric (c.u i) (c.u (last c.size))) c.size (fun _ => rfl) ?_ j h
  intro k l hkl ih hk
  exact (c.away hkl hk.ne (by omega)).trans (ih (by omega))

theorem column (i : Fin n) (hi : i ≠ last c.size) :
    d.metric (c.u i) (c.u (last c.size)) =
      d.metric (c.u (first c.size)) (c.u (last c.size)) := by
  refine up_all (P := fun k => k ≠ last c.size →
    d.metric (c.u k) (c.u (last c.size)) = d.metric (c.u (first c.size)) (c.u (last c.size)))
    c.size (fun _ => rfl) ?_ i hi
  intro k l hkl ih hl
  have hk : k ≠ last c.size := by simp only [last,ne_eq,Fin.ext_iff];omega
  rw [d.metric_symm (c.u l),← c.away hkl hk.symm hl.symm,d.metric_symm _ (c.u k)]
  exact ih hk

theorem corner : d.metric (c.u (first c.size)) (c.u (last c.size)) = 0 := by
  have hn := c.size
  have hh : first c.size ≠ last c.size := by simp only [first,last,ne_eq,Fin.ext_iff];omega
  have he := d.metric_pair (node_root c.endNode) (c.u (first c.size))
  cases alt with
  | false =>
    rw [endNode,(c.B rfl).endPair,ite_eq_right hh,zero_mul,(c.B rfl).endRoot] at he
    omega
  | true =>
    have hp : first c.size < prev c.size := by change 0 < n-2;omega
    rw [endNode,(c.D rfl).endPair,ite_eq_right hh,ite_eq_right hp.ne,add_zero,zero_mul,
      (c.D rfl).endRoot,metric_add_right,c.row _ _ hp] at he
    omega

theorem orthogonal (i j : Fin n) :
    d.metric (c.u i) (c.u j) = if i = j then c.length else 0 := by
  have ht {a b : Fin n} (ha : a < b) : d.metric (c.u a) (c.u b) = 0 := by
    rw [c.row a b ha,c.column a (by simp only [last,ne_eq,Fin.ext_iff];omega),c.corner]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne,ht h]
  · rw [ite_eq_left rfl,c.norm]
  rw [ite_eq_right h.ne.symm,d.metric_symm,ht h]

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
