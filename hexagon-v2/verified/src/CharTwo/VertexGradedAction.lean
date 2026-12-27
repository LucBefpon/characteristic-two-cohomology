import CharTwo.VertexGradedLift

/-!
# Equivariance and independence of comparison

Every semilinear lift computes the same action on local cohomology.
The comparison isomorphism on graded duals therefore intertwines the
contragredient actions. This also proves the group law on the dual for
arbitrary, independently chosen lifts.
-/

noncomputable section
namespace CharTwo.Canonical.Resolution
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K C} {X : G.AlgebraAction R} {U : IndexedAlgebra K R ℤ}
    {A : Resolution U} {e : (A.obj 0).Iso (cochains U 0)}
    {h : Graded U X} {g : G.Point K}

namespace ActionLift

variable (u : A.ActionLift e h g)

theorem maps_incoming {n : ℕ} {j : ℤ} {x : (A.obj n).part j} (hx : x ∈ A.incoming n j) :
    u.app n j x ∈ A.incoming n j := by
  obtain ⟨⟨m,hm⟩,h0⟩ := A.mem_incoming.mp hx
  exact A.mem_incoming.mpr ⟨⟨m,u.killed n m x hm⟩,fun hn => by rw [h0 hn,map_zero]⟩

def onLocal (n : ℕ) (j : ℤ) : Module.End K (A.Local n j) :=
  (A.boundaries n j).liftQ ((A.cls n j).comp (u.onCycles n j)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (A.mem_boundaries x).mp hx
    apply (A.cls_zero_iff _).mpr
    exact ⟨_,u.maps_incoming hy,by rw [←u.commute,he];rfl⟩)

theorem onLocal_cls (n : ℕ) (j : ℤ) (x : A.cycles n j) :
    u.onLocal n j (A.cls n j x) = A.cls n j (u.onCycles n j x) := rfl

variable [CharP K 2] (L : Internal U)

theorem conjugate_onLocal (f : Chain A L.resolution)
    (n : ℕ) (j : ℤ) (x : A.Local n j) :
    L.cochainLocal n j ((u.conjugate f).induced n j x) =
      h.localAction g⁻¹ n j (L.cochainLocal n j (f.induced n j (u.onLocal n j x))) := by
  obtain ⟨y,rfl⟩ := A.cls_surjective n j x
  rfl

theorem compare_action (n : ℕ) (j : ℤ) (x : A.Local n j) :
    A.toCanonical L e n j (u.onLocal n j x) =
      h.localAction g n j (A.toCanonical L e n j x) := by
  let f := lift (A := A) (B := L.resolution) e.forward
  have hf : ∀ j x, (f.map 0).app j x = e.forward.app j x := fun _ _ => rfl
  have he := (u.conjugate f).induced_unique f (u.conjugate_start f hf) n j x
  have hc := u.conjugate_onLocal L f n j x
  rw [he] at hc
  change L.cochainLocal n j (f.induced n j _) = h.localAction g n j
    (L.cochainLocal n j (f.induced n j x))
  rw [hc,←h.localAction_mul,mul_inv_cancel,h.localAction_one]

include L in
theorem independent (v : A.ActionLift e h g) (n : ℕ) (j : ℤ) :
    u.onLocal n j = v.onLocal n j := by
  apply LinearMap.ext
  intro x
  apply (A.toCanonical L e n j).injective
  rw [u.compare_action,v.compare_action]

end ActionLift

variable [CharP K 2] (L : Internal U) (u : ∀ g : G.Point K, A.ActionLift e h g)

include L in
theorem local_one (n : ℕ) (j : ℤ) (x : A.Local n j) :
    (u 1).onLocal n j x = x := by
  apply (A.toCanonical L e n j).injective
  rw [ActionLift.compare_action,h.localAction_one]

include L in
theorem local_mul (g k : G.Point K) (n : ℕ) (j : ℤ) (x : A.Local n j) :
    (u (g*k)).onLocal n j x = (u g).onLocal n j ((u k).onLocal n j x) := by
  apply (A.toCanonical L e n j).injective
  rw [ActionLift.compare_action,ActionLift.compare_action,ActionLift.compare_action,h.localAction_mul]

def dualAction (n : ℕ) (j : ℤ) : G.Point K →* Module.End K (A.Omega n j) where
  toFun g := LinearMap.lcomp K K ((u g⁻¹).onLocal n (-j))
  map_one' := LinearMap.ext fun w => LinearMap.ext fun z => by
    change w ((u (1 : G.Point K)⁻¹).onLocal n (-j) z) = w z
    rw [inv_one,local_one L u]
  map_mul' g k := LinearMap.ext fun w => LinearMap.ext fun z => by
    change w ((u (g*k)⁻¹).onLocal n (-j) z) =
      w ((u k⁻¹).onLocal n (-j) ((u g⁻¹).onLocal n (-j) z))
    rw [mul_inv_rev,local_mul L u]

theorem omegaEquiv_action (g : G.Point K) (n : ℕ) (j : ℤ) (w : Canonical.Omega U n j) :
    A.omegaEquiv L e n j (h.omegaAction n j g w) =
      dualAction L u n j g (A.omegaEquiv L e n j w) := by
  apply LinearMap.ext
  intro x
  change w (h.localAction g⁻¹ n (-j) (A.toCanonical L e n (-j) x)) =
    w (A.toCanonical L e n (-j) ((u g⁻¹).onLocal n (-j) x))
  rw [ActionLift.compare_action]

theorem fixed_generator_iff (n : ℕ) (p : ℤ) :
    (∃ z : A.Omega n p, A.Generates z ∧ ∀ g, dualAction L u n p g z = z) ↔
      ∃ w : Canonical.Omega U n p, Canonical.Generates w ∧ ∀ g, h.omegaAction n p g w = w := by
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨w,rfl⟩ := (A.omegaEquiv L e n p).surjective z
    refine ⟨w,(A.generates_iff L e w).mp hz,fun g => (A.omegaEquiv L e n p).injective ?_⟩
    rw [omegaEquiv_action L u,hg]
  rintro ⟨w,hw,hg⟩
  refine ⟨_,(A.generates_iff L e w).mpr hw,fun g => ?_⟩
  rw [←omegaEquiv_action,hg]

end CharTwo.Canonical.Resolution
