import PhaseTwo.ManuscriptLateCentral
import PhaseTwo.ResidualFactorDifference

/-! # Theorem 12.6, involution jets in a transverse group chart

If the original involution scheme is reduced, a jet in its
transverse factor goes to the reduced involution locus in the torus
quotient. This follows by lifting in the reduced chart and then
using uniqueness in the ambient two-sided chart.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup
open PhaseTwo.Chart PhaseTwo.Multiplicity PhaseTwo.Residual PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {N : AffineGroup K B}
  {j : N.Hom G} {n : G.Point K} {θ : N.Hom N} {H : Subgroup (N.Point K)}
  {r : ℕ} {T : N.Torus r} {ι : Type} {u : Motion G ι}

theorem diagonal_square (hi : n^2 = 1) (hθ : j.comp θ = (conjugate n).comp j)
    {b : N.Point R} (hb : θ.point b = b) (h₂ : b^2 = 1) (t : ι → R) :
    (chartPoint u j n b t t)^2 = 1 := by
  have hn : (base R n)^2 = 1 := by
    change (Point.extend (Algebra.ofId K R) n)^2 = 1
    rw [← map_pow,hi,map_one]
  have hc : j.point b = (base R n)⁻¹ * j.point b * base R n := by
    have he : j.point (θ.point b) = (conjugate n).point (j.point b) :=
      congrArg (fun f : N.Hom G => f.point b) hθ
    rwa [hb,conjugate_point] at he
  have hh : Commute (j.point b) (base R n) :=
    (show base R n * j.point b = j.point b * base R n from by
      rw [mul_assoc] at hc
      exact eq_inv_mul_iff_mul_eq.mp hc).symm
  have hv : (j.point b * base R n)^2 = 1 := by
    rw [hh.mul_pow,← map_pow,h₂,map_one,hn,mul_one]
  rw [chartPoint,mul_assoc (u.atR t) (j.point b) (base R n),pow_two]
  rw [pow_two] at hv
  calc
    _ = u.atR t * ((j.point b * base R n) * (j.point b * base R n)) * (u.atR t)⁻¹ := by group
    _ = 1 := by rw [hv,mul_one,mul_inv_cancel]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Finite ι]

theorem chart_jet (red : N.Reductive) (hi : n^2 = 1)
    (hθ : j.comp θ = (conjugate n).comp j) (h : Factors H T θ)
    (ht : Function.Bijective (joined u j n)) (hr : IsReduced (A ⧸ Inversion.equations G.σ))
    {z : R →ₐ[K] K} (hz : IsNilpotent (RingHom.ker z))
    {b : N.Point R} (hb : θ.point b = b) (h₂ : b^2 = 1) (h₀ : Point.extend z b = 1) :
    OnLocus ((projection (N.separating_of_smooth red.smooth) h.central).point b) := by
  let s := N.separating_of_smooth red.smooth
  obtain ⟨d⟩ := frame_exists T
  obtain ⟨l⟩ := coordinates d (baseI s h.central) ι
  obtain ⟨φ,hφ,hmark,hjet⟩ := full_piece red hi hθ h ht l
  let p := parcel b (0 : ι → R) 0
  have he : z.comp p = center N ι := by
    dsimp only [p]
    rw [comp_parcel,h₀,show z ∘ (0 : ι → R) = 0 from funext
      (fun _ => map_zero z)]
    rfl
  have ha : p.comp (ambient u j n) = (chartPoint u j n b 0 0).eval :=
    ambient_at u j n b _ _
  obtain ⟨x,hx⟩ := onLocus_of_reduced hr (diagonal_square (u := u) hi hθ hb h₂ 0)
  have hxp : x.comp (Inversion.restrict G.σ) = p.comp (ambient u j n) := hx.trans ha.symm
  have hx' : z.comp x = involutionEval n hi := by
    apply AlgHom.ext
    intro a
    obtain ⟨v,rfl⟩ := Inversion.restrict_surjective G.σ a
    change ((z.comp x).comp (Inversion.restrict G.σ)) v = _
    rw [AlgHom.comp_assoc,hxp,← AlgHom.comp_assoc,he,ambient_center,involutionEval_restrict]
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := hjet _ z hz x (hx'.trans hmark.symm)
  have hp : y.comp l.immersion = p := by
    apply ((ambient_jet u j n red.smooth ht) _ z hz (p.comp (ambient u j n))
      (by rw [← AlgHom.comp_assoc,he])).unique
    · constructor
      · rw [← AlgHom.comp_assoc,hy,l.center_at]
      rw [AlgHom.comp_assoc,← hφ,← AlgHom.comp_assoc,hy',hxp]
    exact ⟨he,rfl⟩
  refine ⟨y.comp (baseMap d (baseI s h.central) ι),?_⟩
  apply AlgHom.ext
  intro a
  have hpa := DFunLike.congr_fun hp (MvPolynomial.C a.val)
  rw [AlgHom.comp_apply,l.pulled] at hpa
  exact hpa.trans (poly_C _ _ _)

end
end PhaseTwo.ManuscriptLate
