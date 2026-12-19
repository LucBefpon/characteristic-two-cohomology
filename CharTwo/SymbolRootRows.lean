import CharTwo.SymbolProperHeight

/-!
# The genuine doubled rows of the chosen character lattice

The auxiliary central term in the ordinary enumeration vanishes on
the self-dual monoid. The indexing types below are exactly the finite
height rows of the original algebraic group.
-/
namespace CharTwo.AffineGroup.Flag.Data.Expansion
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (e : d.Expansion)

theorem row_height (m : ℕ) (i : e.row m) : d.properHeight i.val.val = m :=
  (e.proper_self i.val.property.1).trans (e.mem_row.mp i.property)

def doubled : Doubled d.boundedWeights where
  Index m := ↥(e.row m)
  finite _ := inferInstance
  wt _ i := i.val.val + i.val.val
  height m i := by
    change d.properHeight (i.val.val + i.val.val) = _
    rw [e.proper_self (d.Γ.add_mem i.val.property.1 i.val.property.1),d.height_add,
      show d.height i.val.val = m from e.mem_row.mp i.property,two_mul]
  distinct m := by
    intro i j he
    apply Subtype.ext
    apply Subtype.ext
    funext k
    have hk := congrFun he k
    change i.val.val k + i.val.val k = j.val.val k + j.val.val k at hk
    omega
  half _ i := i.val.val
  half_height := e.row_height
  double := by
    rintro m i _ ⟨t,rfl⟩
    change F.T.χ (i.val.val+i.val.val) (F.T.τ t) = F.T.χ i.val.val (F.T.τ t) ^ 2
    rw [F.T.χ_apply,F.T.χ_apply,character_add,Units.val_mul,sq]

theorem doubled_half (m : ℕ) (i : e.row m) : e.doubled.half m i = i.val.val := rfl

theorem doubled_rank (m : ℕ) :
    ∑ i, Module.finrank K (G.Induced d.boundedWeights (e.doubled.half m i)) =
      ∑ i : e.row m, Module.finrank K (G.Induced d.weights i.val.val) := rfl

end
end CharTwo.AffineGroup.Flag.Data.Expansion
