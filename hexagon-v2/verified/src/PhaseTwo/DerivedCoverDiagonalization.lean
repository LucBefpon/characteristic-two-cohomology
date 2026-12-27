import CharTwo.SymbolPairIsomorphism
import PhaseTwo.DerivedCoverRootKernel

/-!
# The geometric scheme kernel as the diagonalizable group of its character lattice
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

open CharTwo.PhaseTwo.AC

theorem SchemeKernel.target (π : Y.Hom G) (e : G.Isomorphism Z) :
    ∃ f : (equations π).scheme.Isomorphism (equations (e.hom.comp π)).scheme,
      (equations (e.hom.comp π)).incl.comp f.hom = (equations π).incl := by
  let U := equations π
  let V := equations (e.hom.comp π)
  have hr (S : Type) [CommRing S] [Algebra K S] :
      (U.incl.point (R := S)).range = (V.incl.point (R := S)).range := by
    apply Subgroup.ext
    intro x
    rw [U.range,V.range]
    change π.point x = 1 ↔ e.hom.point (π.point x) = 1
    exact ⟨fun h => by rw [h,map_one],
      fun h => (Commutator.iso_points e S).injective (h.trans (map_one _).symm)⟩
  obtain ⟨u,v,h,_,hl,hr'⟩ := U.immersion.unique_of_range V.immersion hr
  exact ⟨⟨u,v,hl,hr'⟩,h⟩

theorem coordinates_realized {D : GroupFunctor K} (P : D.Coordinates A) (Q : D.Coordinates B)
    (h : P.Realizes G) :
    ∃ e : G.Isomorphism Q.groupScheme, ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R),
      Q.points R (e.hom.point x) = P.chart R x.eval := by
  rw [h.unique]
  exact ⟨P.change Q,fun _ _ _ x => P.change_points Q x⟩

variable [CharP K 2] [Algebra.FiniteType K B]

section Geometric
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    {π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

theorem Based.realizes_kernel (q : Based d π) (h : SchemeCover π) :
    (RootKernel.coordinates (q.representation h)).Realizes (SchemeKernel.equations π).scheme := by
  intro R _ _ x y
  refine Eq.trans ?_ ((q.kernelEquiv h R).symm.map_mul (kernelPoint π R x.eval)
    (kernelPoint π R y.eval))
  exact congrArg (q.kernelEquiv h R).symm (Subtype.ext
    ((SchemeKernel.equations π).incl.point.map_mul x y))

/-- The induced isomorphism on points is the chosen product-of-coroot identification. -/
theorem Based.diagonal (q : Based d π) (h : SchemeCover π) :
    ∃ e : (SchemeKernel.equations π).scheme.Isomorphism (RootKernel.group d),
      ∀ (R : Type) [CommRing R] [Algebra K R] (x : (SchemeKernel.equations π).scheme.Point R),
        RootKernel.points d R (e.hom.point x) =
          (q.kernelEquiv h R).symm (kernelPoint π R x.eval) :=
  coordinates_realized _ (RootKernel.coordinates (kernelRepresentation d)) (q.realizes_kernel h)

variable [Algebra.FiniteType K A]

theorem SchemeCover.diagonal_over (red : G.Reductive) {ρ : Y.Hom Z} (h : SchemeCover ρ)
    (i : (Hull.scheme (_root_.commutator (G.Point K))).Isomorphism Z) (d : F.Data) :
    Nonempty ((SchemeKernel.equations ρ).scheme.Isomorphism (RootKernel.group d)) := by
  obtain ⟨b,_⟩ := SchemeKernel.target ρ i.reverse
  have h' := h.target i.reverse
  obtain ⟨q⟩ := h'.based red d
  obtain ⟨c,_⟩ := q.diagonal h'
  exact ⟨b.thenIso c⟩

theorem SchemeCover.commutator_diagonal (red : G.Reductive)
    {ρ : Y.Hom (Commutator.group red)} (h : SchemeCover ρ) (d : F.Data) :
    Nonempty ((SchemeKernel.equations ρ).scheme.Isomorphism (RootKernel.group d)) := by
  obtain ⟨i,_⟩ := hull_iso red
  exact h.diagonal_over red i d

end Geometric

variable [Algebra.FiniteType K A]
    {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]

theorem SchemeCover.ground_diagonal (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (hs : SimplyConnected (Y.extendField L))
    {F : (G.extendField L).Flag} (d : F.Data) :
    Nonempty (((SchemeKernel.equations π).scheme.extendField L).Isomorphism (RootKernel.group d)) := by
  obtain ⟨a,_⟩ := SchemeKernel.base_change L π
  obtain ⟨i,_⟩ := Commutator.geometric L red
  obtain ⟨b⟩ := (h.extend hs).diagonal_over (red.extendField L) i d
  exact ⟨a.thenIso b⟩
end
end PhaseTwo.DerivedCover

