import PhaseTwo.RegularLiftAdjust

/-!
# Regularizing a lift through a group homomorphism

Over a square-zero ideal, project the displacement from one regular
family linearly onto the regular infinitesimal functions. Applying the
same operator to all coordinates preserves the group equations and
fixes every coordinate coming from the target.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

variable {p : R →ₐ[L] S} {π : Y.Hom G}

def smallValues (v : Ω → A →ₐ[E] E) (i : E →+* R) (p : R →ₐ[L] S) :
    Submodule L (Ω → R) where
  carrier := {f | f ∈ values v i ∧ ∀ x, f x ∈ RingHom.ker p}
  zero_mem' := ⟨Subalgebra.zero_mem _,fun _ => Ideal.zero_mem _⟩
  add_mem' {f g} hf hg :=
    ⟨Subalgebra.add_mem _ hf.1 hg.1,fun x => Ideal.add_mem _ (hf.2 x) (hg.2 x)⟩
  smul_mem' c f hf := by
    rw [← IsScalarTower.algebraMap_smul R c f]
    exact ⟨Subalgebra.smul_mem _ hf.1 _,fun x => Ideal.mul_mem_left _ _ (hf.2 x)⟩

theorem projection {U : Type} [AddCommGroup U] [Module L U] (W : Submodule L U) :
    ∃ T : U →ₗ[L] U, (∀ x, T x ∈ W) ∧ ∀ x ∈ W, T x = x := by
  obtain ⟨a,ha⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  refine ⟨W.subtype.comp a,fun x => (a x).property,fun x hx => ?_⟩
  exact congrArg W.subtype (LinearMap.congr_fun ha (⟨x,hx⟩ : W))

theorem regularize (hq : RingHom.ker p ^ 2 = ⊥)
    {u : Ω → Y.Point R} (hu : ∀ s, Point.extend p (u s) = 1)
    (hπ : Family v i (fun s => π.point (u s))) :
    ∃ z : Ω → Y.Point R, Family v i z ∧ (∀ s, Point.extend p (z s) = 1) ∧
      ∀ s, π.point (z s) = π.point (u s) := by
  obtain ⟨T,hT,hfix⟩ := projection (smallValues v i p)
  obtain ⟨z,hz,he⟩ := operate hq hu T (fun b => (hT (differences u b)).2)
  refine ⟨z,regular_iff.mpr (fun b => ?_),hz,fun s => ?_⟩
  · rw [he]
    exact (hT _).1
  apply deviation_ext
  intro c
  rw [project_deviation,project_deviation]
  have hmem : differences u (π.pull c) ∈ smallValues v i p := by
    refine ⟨?_,fun a => deviation_mem (hu a) (π.pull c)⟩
    have h := regular_iff.mp hπ c
    rwa [show differences u (π.pull c) = differences (fun s => π.point (u s)) c from
      funext fun s => (project_deviation π (u s) c).symm]
  exact congrFun ((he _).trans (hfix _ hmem)) s

theorem regular_lift (hs : Y.Smooth) (hp : Function.Surjective p)
    (hq : RingHom.ker p ^ 2 = ⊥) (π : Y.Hom G)
    {g : Ω → G.Point R} (hg : Family v i g)
    {f : Ω → Y.Point S} (hf : Family v (p.toRingHom.comp i) f)
    (hl : ∀ s, ∃ y : Y.Point R, π.point y = g s ∧ Point.extend p y = f s) :
    ∃ z : Ω → Y.Point R, Family v i z ∧ (∀ s, π.point (z s) = g s) ∧
      ∀ s, Point.extend p (z s) = f s := by
  obtain ⟨a,ha,he⟩ := family_lift v i hs hp hq hf
  choose b hb hb' using hl
  let u := fun s => b s * (a s)⁻¹
  have hu (s) : Point.extend p (u s) = 1 := by
    unfold u
    rw [map_mul,map_inv,hb',he,mul_inv_cancel]
  have hπ : Family v i (fun s => π.point (u s)) := by
    simp only [u,map_mul,hb,map_inv]
    exact hg.mul (ha.project π).inv
  obtain ⟨z,hz,hz',hzπ⟩ := regularize hq hu hπ
  refine ⟨z * a,hz.mul ha,fun s => ?_,fun s => ?_⟩
  · rw [Pi.mul_apply,map_mul,hzπ,← map_mul]
    unfold u
    rw [inv_mul_cancel_right,hb]
  rw [Pi.mul_apply,map_mul,hz',one_mul,he]

end
end PhaseTwo.RegularLift
