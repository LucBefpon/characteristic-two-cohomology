import PhaseTwo.ToralCover

/-! # Relative squares on the discriminant open -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {N : AffineGroup K B} {ι : Type}
variable {s : ℕ} {S : N.Torus s} {a : Frame S}
  {ψ : N.rightInvariants S.τ.range →ₐ[K] C} {b : N.Point R} {o : ι → R}


variable {l : Coordinates a ψ ι}
    {f : Piece a ψ ι →ₐ[K] Localization.Away (discValue a b)}

theorem diagonal_poly (b : N.Point R) (o : ι → R) :
    (poly b.eval o).range ≤ (parcel b o o).range := by
  have h (y : MvPolynomial ι B) : poly b.eval o y ∈ (parcel b o o).range := by
    induction y using MvPolynomial.induction_on with
    | C c =>
      rw [poly_C]
      exact ⟨MvPolynomial.C c,poly_C _ _ _⟩
    | add p q hp hq => rw [map_add]; exact (parcel b o o).range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,poly_X]
      exact (parcel b o o).range.mul_mem hp ⟨MvPolynomial.X (Sum.inl i),poly_X _ _ _⟩
  rintro _ ⟨y,rfl⟩
  exact h y

theorem compare_range
    (hf : f.comp l.immersion = (loc K (discValue a b)).comp (parcel b o o)) :
    ((loc K (discValue a b)).comp (poly b.eval o)).range ≤ f.range := by
  rintro _ ⟨y,rfl⟩
  obtain ⟨g,hg⟩ := diagonal_poly b o (show poly b.eval o y ∈ (poly b.eval o).range from ⟨_,rfl⟩)
  exact ⟨l.immersion g,(DFunLike.congr_fun hf g).trans (congrArg (loc K _) hg)⟩

theorem squares_away {d : R} {f : C →ₐ[K] Localization.Away d}
    (h : ∀ x : R, loc K d (x^2) ∈ f.range)
    {t : C} (ht : IsUnit t) (hd : f t = loc K d d) : Local.Squares f.toRingHom := by
  intro x
  obtain ⟨⟨y,⟨_,⟨k,rfl⟩⟩⟩,hy⟩ := IsLocalization.surj (Submonoid.powers d) x
  change x * loc K d (d^k) = loc K d y at hy
  obtain ⟨a,ha⟩ := h y
  change f a = _ at ha
  have he : x * f (t^k) = loc K d y := by rw [map_pow,hd,← map_pow,hy]
  obtain ⟨z,hz⟩ := (show (t^k)^2 ∣ a from ((ht.pow k).pow 2).dvd)
  refine ⟨z,?_⟩
  change f z = x ^ 2
  apply ((((ht.pow k).pow 2).map f)).mul_left_cancel
  rw [← map_mul,← hz,ha,map_pow,map_pow,mul_comm,← mul_pow,he]

theorem compare_squares
    (hf : f.comp l.immersion = (loc K (discValue a b)).comp (parcel b o o))
    (hs : Local.Squares (poly b.eval o).toRingHom) : Local.Squares f.toRingHom := by
  refine squares_away (fun x => ?_) (immersion_disc l) ?_
  · obtain ⟨g,hg⟩ := hs x
    exact compare_range hf ⟨g,congrArg (loc K _) hg⟩
  exact (DFunLike.congr_fun hf _).trans (congrArg (loc K _) (parcel_disc a b o))

end
end PhaseTwo.Toral
