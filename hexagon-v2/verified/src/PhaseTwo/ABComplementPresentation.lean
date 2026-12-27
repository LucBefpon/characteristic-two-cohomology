import PhaseTwo.ABComplementProduct

/-! # The pointwise criterion implies the identical scheme factorization -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}
variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}


theorem Factors.ground [Infinite K] (h : Factors (ray T η) ι K) :
    Complement T η (ι.point (R := K)).range := by
  apply complement_iff.mpr
  constructor
  · rintro _ ⟨m,rfl⟩
    rw [← parabolic_ground]
    exact h.range m
  intro y hy
  obtain ⟨m,hm⟩ := h.lift (centralizes_ray.mpr (ground_iff.mpr hy))
  refine ⟨ι.point m,⟨⟨m,rfl⟩,limit_ground.mp hm⟩,?_⟩
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  exact congrArg ι.point (h.unique (limit_ground.mpr hn) hm)

theorem limit_of_moved {u : G.Point R} (hu : u ∈ radical ρ R)
    (hw : ABReview.Centralizes ρ (u⁻¹*w*u)) : LimitOver ρ w (u⁻¹*w*u) := by
  simpa only [inv_inv,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using
    (constant_limit hw).move ((radical ρ R).inv_mem hu)

theorem factors_of_moved {u : G.Point R} (hu : u ∈ radical ρ R)
    (hi : Function.Injective (ι.point (R := R)))
    (he : ∀ w : G.Point R, w ∈ ι.point.range ↔ ABReview.Centralizes ρ (u⁻¹*w*u)) :
    Factors ρ ι R := by
  have hl (m : L.Point R) : LimitOver ρ (ι.point m) (u⁻¹*ι.point m*u) :=
    limit_of_moved hu ((he _).mp ⟨m,rfl⟩)
  apply factors_iff.mpr
  refine ⟨fun m => ⟨_,hl m⟩,fun w hw => ?_⟩
  have hx : u*w*u⁻¹ ∈ ι.point.range := by
    rw [he,show u⁻¹*(u*w*u⁻¹)*u = w by group]
    exact hw
  obtain ⟨m,hm⟩ := hx
  have hm' := hl m
  have hf : LimitOver ρ (ι.point m) w := by
    simpa only [hm,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hm'
  refine ⟨m,hf,fun n hn => hi ?_⟩
  have h := ((hl n).unique hn).trans (hf.unique (hl m))
  exact mul_left_cancel (mul_right_cancel h)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- The same cocharacter and the same complement work on every test ring.
No infinitesimal product hypothesis is imposed. -/
theorem Complement.scheme (h : Complement T η (ι.point (R := K)).range)
    (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion) :
    SchemeComplement (ray T η) ι := by
  obtain ⟨u,hu,_⟩ := h.transport
  intro R _ _
  have h0 : u ∈ radical (ray T η) K := by rw [radical_ground]; exact hu.1
  have h1 : base R u ∈ radical (ray T η) R := radical_extend h0 (Algebra.ofId K R)
  apply factors_of_moved h1 hc.injective
  intro w
  rw [hu.points redL red hc,centralizes_ray]

theorem factors_iff_scheme (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion) :
    Factors (ray T η) ι K ↔ SchemeComplement (ray T η) ι :=
  ⟨fun h => h.ground.scheme redL red hc,fun h => h K⟩

theorem levi_iff_scheme_complement (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ι.ClosedImmersion ∧ ∃ (s : ℕ) (T : G.Torus s) (η : Lattice s),
      SchemeComplement (ray T η) ι := by
  rw [levi_iff_complement redL red]
  constructor
  · rintro ⟨hc,s,D,μ,h⟩
    exact ⟨hc,s,D,μ,h.scheme redL red hc⟩
  rintro ⟨hc,s,D,μ,h⟩
  exact ⟨hc,s,D,μ,(h K).ground⟩

end
end PhaseTwo.ABComplement
