import PhaseTwo.RepTowerAction

/-!
# Descent of a common pointed presentation along a surjection
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}

theorem pointed_equiv (f : A →ₐ[K] C) (g : B →ₐ[K] E)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (i : B →ₐ[K] A) (hi : Function.Surjective i)
    (p : C →ₐ[K] K) (q : E →ₐ[K] K)
    (hz : ∀ b, f (i b) = 0 ↔ g b = 0) (hp : ∀ b, p (f (i b)) = q (g b)) :
    ∃ e : E ≃ₐ[K] C, (∀ b, e (g b) = f (i b)) ∧ p.comp e.toAlgHom = q := by
  let l := AlgHom.liftOfSurjective g hg (f.comp i) (fun b hb => (hz b).mpr hb)
  have he (b) : l (g b) = f (i b) := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hij : Function.Bijective l := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c
      obtain ⟨b,rfl⟩ := hg c
      rw [he,hz]
      exact id
    intro c
    obtain ⟨a,rfl⟩ := hf c
    obtain ⟨b,rfl⟩ := hi a
    exact ⟨g b,he b⟩
  refine ⟨AlgEquiv.ofBijective l hij,he,AlgHom.ext ?_⟩
  intro c
  obtain ⟨b,rfl⟩ := hg c
  change p (l (g b)) = _
  rw [he,hp]

theorem iso_point_surj (i : G.Isomorphism Q) :
    Function.Surjective (i.hom.point (R := K)) := by
  intro y
  refine ⟨i.inv.point y,?_⟩
  exact congrArg (fun f : Q.Hom Q => f.point y) i.right

theorem translate_surj (i : G.Isomorphism Q) (g : Q.Point K) (P : Q.Point K → Prop) :
    (∀ x, P (i.hom.point x * g)) ↔ ∀ y, P y := by
  refine ⟨?_,fun h _ => h _⟩
  intro h y
  obtain ⟨x,hx⟩ := iso_point_surj i (y*g⁻¹)
  simpa only [hx,inv_mul_cancel_right] using h x


end PhaseTwo.Rep
