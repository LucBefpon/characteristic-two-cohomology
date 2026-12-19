import CharTwo.CoverRank
import CharTwo.BarStabilizerDescent

/-!
# Scheme stabilizer of the covering orbit

The ring of right invariants separates the cosets on geometric points.
Full rank gives smoothness of its scheme stabilizer. Its ideal is
therefore exactly the radical defining the reduced original stabilizer.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)


theorem mem_stabilizer_eval (g : G.Point K) :
    g ∈ Y.stabilizer y ↔ g.eval.comp (Y.orbitAt y) = y := by
  rw [← Y.schemeStabilizer_field,Y.orbitAt_comp]
  rfl

theorem orbit_counit (b : B) : G.ε (Y.orbitAt y b) = y b :=
  DFunLike.congr_fun ((Y.mem_stabilizer_eval y 1).mp (Subgroup.one_mem _)) b

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)

theorem cover_augmentation (b : B) : Y.coverPoint y (h.upper b) = y b :=
  Y.orbit_counit y b

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)
include h

theorem cover_stabilizer_field :
    (Y.coverAction y s).stabilizer (Y.coverPoint y) = Y.stabilizer y := by
  apply Subgroup.ext
  intro g
  rw [mem_stabilizer_eval,Y.cover_orbit y s,Y.mem_stabilizer_eval y]
  constructor
  · intro he
    apply AlgHom.ext
    intro b
    exact (DFunLike.congr_fun he (h.upper b)).trans (h.cover_augmentation b)
  · intro he
    have hg := (Y.mem_stabilizer_eval y g).mpr he
    apply AlgHom.ext
    intro a
    have ha : G.regularR g a.val = a.val :=
      (h.right_eq.le a.property : a.val ∈ G.rightInvariants (Y.stabilizer y)) g hg
    have hh := G.regular_right a.val g 1
    rw [ha,one_mul] at hh
    exact hh.symm

omit h [IsAlgClosed K] in
theorem smooth_reduced (U : G.SubgroupEquations) (hu : U.scheme.Smooth) : IsReduced U.Coord := by
  let : Algebra.FiniteType K U.Coord := Algebra.FiniteType.of_surjective U.π U.immersion
  exact Smooth.reduced (G := U.scheme) hu

variable [IsDomain A] [Algebra.FiniteType K B]

theorem cover_stabilizer_ideal :
    ((Y.coverAction y s).schemeStabilizer (Y.coverPoint y)).ideal =
      Hull.ideal (Y.stabilizer y) := by
  rw [← h.cover_stabilizer_field s,← stabilizer_radical]
  apply le_antisymm Ideal.le_radical
  rintro a ⟨n,hn⟩
  let := smooth_reduced _ (h.cover_stabilizer_smooth s)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsNilpotent.eq_zero
  exact ⟨n, by rw [←map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩

theorem cover_stabilizer_radical :
    ((Y.coverAction y s).schemeStabilizer (Y.coverPoint y)).ideal =
      (Y.schemeStabilizer y).ideal.radical := by
  rw [h.cover_stabilizer_ideal s,h.stabilizer_reduction]

end OrbitRow

end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.cover_stabilizer_radical
