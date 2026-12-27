import CharTwo.CoverAction
import CharTwo.DegreeFrobenius
import CharTwo.BarStabilizerSmooth

/-!
# Full orbit rank on the reduced-stabilizer cover

Every function on the cover invariant under the first kernel becomes
a square on G. Its unique square root is still right invariant. Hence
the field-degree calculation applied to the cover forces full rank,
even when the original orbit map is inseparable.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

theorem cover_first :
    (Y.coverAction y s).firstInvariants = squares K (Y.reducedRight y) := by
  refine le_antisymm ?_ (Y.coverAction y s).squares_le
  intro x hx
  have he := (Y.coverAction y s).orbitAt_square (Y.coverPoint y) s hx
  rw [Y.cover_orbit y s] at he
  obtain ⟨a,ha⟩ := (mem_squares_iff (K := K) _).mp he
  have hi : a ∈ Y.reducedRight y := by
    let := G.coordinate_char
    let := s.reduced
    rw [Y.reducedRight_eq y (G.separating_of_smooth s)]
    intro g hg
    apply frobenius_inj A 2
    change G.rightPull g a ^ 2 = a ^ 2
    rw [← map_pow,ha]
    have hm := (Y.reducedRight_eq y (G.separating_of_smooth s)).le x.property
    exact hm g hg
  exact (mem_squares_iff (K := K) x).mpr ⟨⟨a,hi⟩,Subtype.ext ha⟩

omit s in
theorem rank_of_squares [Algebra.FiniteType K B] [IsDomain B] {D : ℕ}
    (dense : ∀ b, (∀ g : G.Point K, g.eval (Y.orbitAt y b) = 0) → b = 0)
    (dim : ringKrullDim B = D) (he : Y.firstInvariants = squares K B) :
    Module.finrank K (LinearMap.range (Y.orbitDifferential y)) = D := by
  let : CharP B 2 := charP_of_injective_ringHom (algebraMap K B).injective 2
  apply Nat.pow_right_injective (a := 2) (by decide)
  change 2 ^ Module.finrank K (LinearMap.range (Y.orbitDifferential y)) = 2^D
  rw [← Degree.frobenius_degree K dim]
  symm
  apply Y.dense_degree y _ _ _ dense
  intro x
  rw [← Y.first_eq_lie,he,mem_squares_iff]
  rfl

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)
variable [Algebra.FiniteType K B] [IsDomain A]
include h

theorem cover_rank :
    Module.finrank K (LinearMap.range ((Y.coverAction y s).orbitDifferential (Y.coverPoint y))) = D := by
  let := h.right_finiteType s
  exact (Y.coverAction y s).rank_of_squares (Y.coverPoint y) (Y.cover_dense y s)
    h.right_dimension (Y.cover_first y s)

theorem cover_stabilizer_smooth :
    ((Y.coverAction y s).schemeStabilizer (Y.coverPoint y)).scheme.Smooth := by
  let := h.right_finiteType s
  intro R S _ _ _ _ p
  exact AlgebraAction.smooth_of_full_rank s (Y.cover_dense y s) h.right_dimension (h.cover_rank s) p

end OrbitRow

end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.cover_stabilizer_smooth
