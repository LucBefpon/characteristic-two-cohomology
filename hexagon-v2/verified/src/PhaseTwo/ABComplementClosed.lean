import PhaseTwo.ABComplementPresentation

/-! # Automatic closedness of a scheme Levi complement -/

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


section InfiniteField
variable [Infinite K]

theorem fixed_range (sep : L.separating)
    (h : ∀ p : L.Point K, ABReview.Centralizes ρ (ι.point p)) (q : L.Point R) :
    ABReview.Centralizes ρ (ι.point q) := by
  apply centralizes_iff_scale.mpr
  intro z
  let g := scale ρ K z
  have e : ((conjugate g).comp ι).pull = ι.pull := by
    apply AlgHom.ext
    intro a
    apply sep
    intro p
    have hv : g*ι.point p = ι.point p*g := centralizes_iff_scale.mp (h p) z
    exact congrArg (fun v => v.eval a) ((conjugate_eq_iff _ _).mpr hv)
  have eq : (conjugate g).point (ι.point q) = ι.point q :=
    Point.ext (congrArg (q.eval.comp ·) e)
  rw [conjugate_point,mul_assoc,inv_mul_eq_iff_eq_mul] at eq
  exact eq.symm

theorem centralizes_move (u : G.Point K) :
    ABReview.Centralizes ((conjugate u⁻¹).comp ρ) w ↔
      ABReview.Centralizes ρ ((base R u)⁻¹*w*base R u) := by
  rw [centralizes_iff_scale,centralizes_iff_scale]
  apply forall_congr'
  intro z
  change base R ((conjugate u⁻¹).point (scale ρ K z)) * w =
    w * base R ((conjugate u⁻¹).point (scale ρ K z)) ↔ _
  constructor
  · intro h
    have e := congrArg (conjugate u).point h
    simpa only [conjugate_at,conjugate_point,base_mul,base_inv,inv_inv,mul_assoc,
      inv_mul_cancel_left,inv_mul_cancel,mul_one] using e
  intro h
  have e := congrArg (conjugate u⁻¹).point h
  simpa only [conjugate_at,conjugate_point,base_mul,base_inv,inv_inv,mul_assoc,
    mul_inv_cancel_left,mul_inv_cancel,mul_one] using e

theorem SchemeComplement.identify (h : SchemeComplement ρ ι) (sep : L.separating)
    (hu : u ∈ radical ρ K)
    (hK : ∀ p : L.Point K, ABReview.Centralizes ρ (u⁻¹*ι.point p*u)) :
    ABReview.IsCentralizer ι ((conjugate u⁻¹).comp ρ) := by
  have hf (p : L.Point K) : ABReview.Centralizes ((conjugate u⁻¹).comp ρ) (ι.point p) :=
    (centralizes_move _).mpr (hK p)
  constructor
  · intro R _ _
    exact (h R).mono
  intro R _ _ w
  constructor
  · rintro ⟨q,rfl⟩
    exact fixed_range sep hf q
  intro hw
  have hu' : base R u ∈ radical ρ R := radical_extend hu (Algebra.ofId K R)
  have hl := limit_of_moved hu' ((centralizes_move _).mp hw)
  obtain ⟨m,hm⟩ := (h R).lift hl.fixed
  have h' := limit_of_moved hu' ((centralizes_move _).mp (fixed_range sep hf m))
  exact ⟨m,mul_left_cancel (mul_right_cancel (h'.unique hm))⟩

end InfiniteField

theorem SchemeComplement.closed [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] (h : SchemeComplement (ray T η) ι) (redL : L.Reductive) :
    ι.ClosedImmersion := by
  obtain ⟨u,hu,_⟩ := (h K).ground.transport
  have hu' : u ∈ radical (ray T η) K := by rw [radical_ground];exact hu.1
  apply ABReview.IsCentralizer.closed
    (h.identify (L.separating_of_smooth redL.smooth) hu' ?_)
  intro p
  exact centralizes_ray.mpr (ground_iff.mpr ((hu.2 _).mp ⟨p,rfl⟩))

end
end PhaseTwo.ABComplement
