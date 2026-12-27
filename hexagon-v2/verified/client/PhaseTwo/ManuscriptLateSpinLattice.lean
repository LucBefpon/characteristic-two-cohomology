import PhaseTwo.ManuscriptLateSpinKernelPowers

/-! # Corollary 12.4, the missing spin character and the order-two kernel -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
namespace Diagram
variable (c : Diagram d n alt)

def partialSum (i : Fin n) := ∑ j ∈ Finset.univ.filter (· ≤ i), c.u j

theorem partial_pair (i j k : Fin n) (h : j.val+1 = k.val) :
    Lattice.pair (c.partialSum i) (d.coroot (c.s j).val) = if i = j then 1 else 0 := by
  rw [partialSum,sum_pair]
  simp [c.eval j k h,Finset.sum_sub_distrib]
  split_ifs <;> omega

theorem generate {V : Type} [AddCommGroup V] (u v : F.P →ₗ[ℤ] V)
    (h : ∀ i, u (c.u i) = v (c.u i)) (hc : u c.character = v c.character) : u = v := by
  apply LinearMap.ext
  intro a
  let x := ∑ i, Lattice.pair a (d.coroot (c.s i).val) • c.partialSum i
  let q := Lattice.pair (a - x) (d.coroot c.endNode.val)
  have he : a = x + q • c.character := by
    apply c.coords.1
    funext i
    change Lattice.pair a _ = Lattice.pair _ _
    rw [add_pair,smul_pair,c.character_eval]
    by_cases hi : i = c.endNode
    · rw [ite_eq_left hi,mul_one,hi]
      unfold q
      rw [sub_pair]
      ring
    rw [ite_eq_right hi,mul_zero,add_zero]
    obtain ⟨j,rfl⟩ := c.s.surjective i
    have hj : j ≠ last c.size := fun he => hi (congrArg c.s he)
    have hj' : j.val+1 < n := by simp only [last,ne_eq,Fin.ext_iff] at hj; omega
    unfold x
    rw [sum_pair]
    simp only [smul_pair,c.partial_pair _ j ⟨_,hj'⟩ rfl,mul_ite,mul_one,mul_zero]
    simp
  have hx : u x = v x := by
    simp only [x,partialSum,map_sum,map_smul,h]
  conv_lhs => rw [he,map_add,map_smul,hx,hc,← map_smul,← map_add,← he]

def axis : F.Y :=
  d.coroot c.endNode.val + if alt then d.coroot (c.s (prev c.size)).val else 0

theorem axis_character : Lattice.pair c.character c.axis = 1 := by
  have h : c.s (prev c.size) ≠ c.endNode :=
    c.s.injective.ne (by have := prev_last c.size; omega)
  rw [axis,pair_add,c.character_eval,ite_eq_left rfl]
  split
  · rw [c.character_eval,ite_eq_right h,add_zero]
  rw [pair_zero,add_zero]

theorem axis_weight (i : Fin n) : Even (Lattice.pair (c.u i) c.axis) := by
  rw [axis,pair_add]
  cases alt
  · rw [endNode,(c.B rfl).endPair,ite_eq_right (by decide : false ≠ true),pair_zero,add_zero]
    split <;> decide
  rw [endNode,(c.D rfl).endPair,ite_eq_left rfl,c.eval _ _ (prev_last c.size)]
  exact ⟨(if i = prev c.size then 1 else 0),by ring⟩

end Diagram
end
end PhaseTwo.ManuscriptLate.Orthogonal
