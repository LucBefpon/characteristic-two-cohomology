import PhaseTwo.IntervalProduct

/-!
# The residual orbit map on the actual product chart

Any choice of the lift over the central quotient differs from its
fixed factor by an element of the inverted torus. Conjugating by a
square root absorbs this factor within the chosen Borel.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable {N : AffineGroup K B} {r : ℕ} {T : N.Torus r} {j : N.Hom G} {θ : N.Hom N}
    {H : Subgroup (N.Point K)} {ι : Type} {u : Motion G ι}
    {a : Frame T} {s : N.separating}

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem absorb (hθ : j.comp θ = (conjugate n).comp j)
    (h : Factors H T θ) (ht : ∀ t ∈ T.τ.range, j.point t ∈ F.plus)
    (m : N.Point K) {t : N.Point K} (hm : t ∈ T.τ.range) :
    UpperConj F (j.point m*n) (j.point (m*t)*n) := by
  obtain ⟨z,hz,rfl⟩ := T.pow_surjective (M := 2) (by decide) hm
  have he : n⁻¹ * j.point z * n = (j.point z)⁻¹ := by
    have he' : j.point (θ.point z) = (conjugate n).point (j.point z) :=
      congrArg (fun f : N.Hom G => f.point z) hθ
    rw [h.inverse z hz,map_inv,conjugate_point] at he'
    exact he'.symm
  have hn : n * (j.point z)⁻¹ = j.point z * n := by
    rw [← he,← mul_assoc n,← mul_assoc n,mul_inv_cancel,one_mul]
  have hc : j.point z * j.point m = j.point m * j.point z := by
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp (h.central hz) m]
  refine ⟨j.point z,ht z hz,?_⟩
  rw [map_mul,map_pow,pow_two,← mul_assoc,hc,mul_assoc _ n,hn]
  group

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem decomposition (s : N.separating) (hθ : j.comp θ = (conjugate n).comp j)
    (h : Factors H T θ) (ht : ∀ t ∈ T.τ.range, j.point t ∈ F.plus)
    (hu : Inside u F.plus) (b : N.Point K) (z : ι → K) :
    ∃ m : (Hull.scheme H).Point K,
      (projection s h.central).point b = (h.map s).point m ∧
      UpperConj F ((j.comp (Hull.incl H)).point m*n) (chartPoint u j n b z z) := by
  obtain ⟨m,hm,t,hmt,rfl⟩ := h.product b
  have ht' : (projection s h.central).point t = 1 :=
    (fibre s h.central _).mpr (by rwa [T.splitMap_ground])
  refine ⟨Hull.member H hm,?_,?_⟩
  · change (projection s h.central).point _ =
      (projection s h.central).point ((Hull.incl H).point (Hull.member H hm))
    rw [map_mul,ht',mul_one,Hull.incl_member]
  · change UpperConj F (j.point ((Hull.incl H).point (Hull.member H hm))*n) _
    rw [Hull.incl_member]
    apply (absorb hθ h ht m hmt).trans
    exact ⟨u.atR z,hu z,by rw [chartPoint,← mul_assoc];rfl⟩

omit [Algebra.FiniteType K A] in
theorem transfer (s : N.separating) (h : Factors H T θ) : Transfer (h.map s) :=
  ⟨h.bijective s,h.squares s⟩

omit [Algebra.FiniteType K A] in
theorem graph (hθ : j.comp θ = (conjugate n).comp j)
    (h : Factors H T θ) (ht : ∀ t ∈ T.τ.range, j.point t ∈ F.plus)
    (hu : Inside u F.plus) (l : Coordinates a (baseI s h.central) ι)
    {φ : G.Involutions →ₐ[K] Piece a (baseI s h.central) ι}
    (he : φ.comp (Inversion.restrict G.σ) = l.immersion.comp (ambient u j n)) :
    Graph F (j.comp (Hull.incl H)) n (h.map s) φ (baseMap a (baseI s h.central) ι) := by
  intro v
  let b := Point.extend v l.b
  let z := v ∘ outer a (baseI s h.central) (ι := ι)
  obtain ⟨m,hm,hb⟩ := decomposition s hθ h ht hu b z
  have hq : (v.comp (baseMap a (baseI s h.central) ι)).comp (baseI s h.central) =
      ((h.map s).point m).eval := by
    rw [← hm,AlgHom.comp_assoc,← l.proj]
    rfl
  refine ⟨m,chartPoint u j n b z z,(transfer s h).inv ((inv_lift _).mp ⟨_,hq.symm⟩),hq,?_,hb⟩
  rw [AlgHom.comp_assoc,he,← AlgHom.comp_assoc,Coordinates.immersion,comp_parcel,ambient_at]

end
end PhaseTwo.Interval
