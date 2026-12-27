import PhaseTwo.ManuscriptEarlySpecialDiagonal

/-! # The split diagonal torus on all test algebras -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable (K) (n : ℕ)

def split : (group K n).SplitMap n where
  hom R _ _ := (points K n R).symm.toMonoidHom.comp (diagonalHom n R)
  natural := by
    intro R S _ _ _ _ f t
    apply Point.ext
    apply hom_ext
    intro i j
    let g := Units.map f.toRingHom.toMonoidHom
    change f (((points K n R).symm (diagonal t)).eval (entry K n i j)) =
      ((points K n S).symm (diagonal (g ∘ t))).eval (entry K n i j)
    rw [points_symm_eval,points_symm_eval,diagonal_apply,diagonal_apply]
    have he : g (value t i) = value (g ∘ t) i := by
      cases i using Fin.lastCases <;> simp [map_prod]
    split
    · exact congrArg Units.val he
    · exact map_zero _

def torus : (group K n).Torus n :=
  Torus.ofCoordinates ((split K n).hom K) (split K n).regular fun i =>
    ⟨entry K n i.castSucc i.castSucc,fun t => by
      change ((points K n K).symm (diagonal t)).eval _ = _
      rw [points_symm_eval,diagonal_apply,ite_eq_left rfl,value_cast]⟩

theorem torus_matrix (t : TorusPoints K n) :
    points K n K ((torus K n).τ t) = diagonal t :=
  (points K n K).apply_symm_apply _

theorem torus_entry (t : TorusPoints K n) (i j : I n) :
    ((torus K n).τ t).eval (entry K n i j) =
      if i = j then (character (letter i) t).val else 0 := by
  rw [← points_entry,torus_matrix,diagonal_apply,character_letter]

end
end PhaseTwo.Manuscript.Special
