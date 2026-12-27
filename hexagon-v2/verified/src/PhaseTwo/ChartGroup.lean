import PhaseTwo.ChartReduced
import PhaseTwo.ChartFixed

/-!
# The involution chart for the central quotient

The comorphism is defined on the actual principal open in the product
and satisfies unique lifting at its marked point. The formula retained
for the comorphism on the ambient group will also be used on orbit
closures.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

open MvPolynomial
variable {r : ℕ} {T : N.Torus r} {ι : Type} (d : Frame T)
    (f : N.rightInvariants T.τ.range →ₐ[K] C)

variable {d f}

variable {θ : N.Hom N} {H : Subgroup (N.Point K)}
variable {u : Motion G ι} {j : N.Hom G} {n : G.Point K}
variable [CharP K 2] [IsAlgClosed K]

omit [CharP K 2] [IsAlgClosed K] in
theorem inv_lift (x : G.Point K) :
    (∃ w : G.Involutions →ₐ[K] K, x.eval = w.comp (Inversion.restrict G.σ)) ↔ x ^ 2 = 1 := by
  constructor
  · rintro ⟨w,hw⟩
    have he : x = Point.extend w G.universalI := Point.ext hw
    rw [he,← map_pow,G.universalI_sq,map_one]
  exact fun hx => ⟨involutionEval x hx,rfl⟩

def atIdentity (G : AffineGroup K A) : G.Involutions →ₐ[K] K :=
  involutionEval 1 (one_pow _)

abbrev baseI (s : N.separating) (hc : T.τ.range ≤ Subgroup.center (N.Point K)) :=
  Inversion.restrict (quotientGroup s hc).σ

omit [CharP K 2] [IsAlgClosed K] in
theorem baseI_origin (s : N.separating) (hc : T.τ.range ≤ Subgroup.center (N.Point K)) :
    (atIdentity (quotientGroup s hc)).comp (baseI s hc) =
      N.ε.comp (N.rightInvariants T.τ.range).val := rfl

theorem lands (hi : n⁻¹ = n) (hθ : j.comp θ = (conjugate n).comp j)
    (h : Factors H T θ) (s : N.separating)
    (l : Coordinates d (baseI s h.central) ι)
    (v : Piece d (baseI s h.central) ι →ₐ[K] K) :
    ∃ y : G.Involutions →ₐ[K] K,
      v.comp (l.immersion.comp (ambient u j n)) = y.comp (Inversion.restrict G.σ) := by
  rw [← AlgHom.comp_assoc,Coordinates.immersion,comp_parcel,ambient_at,inv_lift]
  apply fixed_diagonal u j n hi hθ h s
  apply (inv_lift _).mp
  exact ⟨v.comp (baseMap _ _ _),by
    change v.comp (l.b.eval.comp (N.rightInvariants T.τ.range).val) = _
    rw [l.proj,AlgHom.comp_assoc]⟩

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Finite ι]

theorem full_piece (red : N.Reductive) (hi : n^2 = 1)
    (hθ : j.comp θ = (conjugate n).comp j) (h : Factors H T θ)
    (ht : Function.Bijective (joined u j n))
    (l : Coordinates d (baseI (N.separating_of_smooth red.smooth) h.central) ι) :
    let s := N.separating_of_smooth red.smooth
    let m := mark (baseI_origin s h.central) d ι
    ∃ φ : G.Involutions →ₐ[K] Piece d (baseI s h.central) ι,
      φ.comp (Inversion.restrict G.σ) = l.immersion.comp (ambient u j n) ∧
      m.comp φ = involutionEval n hi ∧ JetAt φ m := by
  intro s m
  let Q := quotientGroup s h.central
  let := h.target_finite red
  let := Inversion.locus_reduced Q.σ
  let := Inversion.locus_reduced G.σ
  have hi' := (invol_iff n).mp hi
  obtain ⟨φ,hφ,_⟩ := induces (Inversion.restrict_surjective G.σ) _
    (lands (u := u) hi' hθ h s l)
  have hm : m.comp l.immersion = center N ι := l.center_at (baseI_origin s h.central)
  refine ⟨φ,hφ,?_,?_⟩
  · have h₁ : (m.comp φ).comp (Inversion.restrict G.σ) = n.eval := by
      rw [AlgHom.comp_assoc,hφ,← AlgHom.comp_assoc,hm,ambient_center]
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := Inversion.restrict_surjective G.σ a
    exact DFunLike.congr_fun h₁ b
  let := poly_type K (ι ⊕ ι) B
  have hf := ambient_jet u j n red.smooth ht
  obtain ⟨z,hz,hz'⟩ := fixed_near u j n hi' hθ h s hf
  refine jet_along (p := Inversion.restrict G.σ) (g := l.immersion) (f := ambient u j n)
    (by rwa [hm]) hφ.symm (Inversion.restrict_surjective G.σ)
    (l.covers (Inversion.restrict_surjective Q.σ)) (s := z) (by rwa [hm]) ?_
  intro v w hv hv' he
  obtain ⟨b,x,y,rfl⟩ := as_parcel N v
  rw [ambient_at] at he
  obtain ⟨rfl,hq⟩ := (hz' b x y hv).mp ((inv_lift _).mp ⟨w,he⟩)
  obtain ⟨a,ha⟩ := (inv_lift _).mpr hq
  obtain ⟨u',hu',_⟩ := l.lift b x a ha (isUnit_iff_ne_zero.mpr hv')
  exact ⟨u',hu'⟩

end
end PhaseTwo.Chart
