import AstraSprint.OrbitClosure
import AstraSprint.Lines

/-!
# Orbit closures, their coordinate algebras and restriction

A presentation of an orbit closure is an equivariant quotient whose orbit
pullback is injective. The quotient by the vanishing ideal of the orbit
has such a presentation. This formulation lets the cone use its existing
coordinate ring and the involution locus use the kernel of the orbit map.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} {Y : G.AlgebraAction C} {z : C →ₐ[K] K}
    {π : B →ₐ[K] C}

/-- All the data refer to the specified point, including its orbit map. -/
structure Model (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (z : C →ₐ[K] K) (π : B →ₐ[K] C) : Prop where
  onto : Function.Surjective π
  equiv : X.Equivariant Y π
  base : ∀ f, z (π f) = y f
  inj : Function.Injective (Y.orbitAt z)

theorem compare_pull (sep : G.separating) (he : X.Equivariant Y π)
    (hp : ∀ f, z (π f) = y f) (f : B) :
    Y.orbitAt z (π f) = X.orbitAt y f := by
  apply sep
  intro g
  rw [orbitAt_eval,orbitAt_eval,Equivariant.on_act he,hp]

theorem Model.stabilizer (h : Model X y Y z π) : Y.stabilizer z = X.stabilizer y := by
  ext g
  rw [mem_stabilizer,mem_stabilizer]
  constructor
  · intro hg
    apply AlgHom.ext
    intro f
    have e := DFunLike.congr_fun hg (π f)
    rw [AlgHom.comp_apply,Equivariant.on_act h.equiv,h.base,h.base] at e
    exact e
  intro hg
  apply AlgHom.ext
  intro a
  obtain ⟨f,rfl⟩ := h.onto a
  rw [AlgHom.comp_apply,Equivariant.on_act h.equiv,h.base,h.base]
  exact DFunLike.congr_fun hg f

theorem Model.ker (h : Model X y Y z π) (sep : G.separating) (f : B) :
    π f = 0 ↔ X.orbitAt y f = 0 := by
  rw [← compare_pull sep h.equiv h.base, map_eq_zero_iff _ h.inj]

def ideal (X : G.AlgebraAction B) (y : B →ₐ[K] K) : Ideal B :=
  RingHom.ker (X.orbitAt y).toRingHom

abbrev Closed (X : G.AlgebraAction B) (y : B →ₐ[K] K) := B ⧸ ideal X y

def res (X : G.AlgebraAction B) (y : B →ₐ[K] K) : B →ₐ[K] Closed X y :=
  Ideal.Quotient.mkₐ K _

theorem res_zero (X : G.AlgebraAction B) (y : B →ₐ[K] K) (f : B) :
    res X y f = 0 ↔ X.orbitAt y f = 0 := Ideal.Quotient.eq_zero_iff_mem

theorem res_surj (X : G.AlgebraAction B) (y : B →ₐ[K] K) :
    Function.Surjective (res X y) := Ideal.Quotient.mkₐ_surjective K _

def point (X : G.AlgebraAction B) (y : B →ₐ[K] K) : Closed X y →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ y fun f hf => by
    have e := orbitAt_eval X y 1 f
    rw [show X.orbitAt y f = 0 from hf,map_zero,inv_one,act_one,AlgHom.id_apply] at e
    exact e.symm

theorem point_res (X : G.AlgebraAction B) (y : B →ₐ[K] K) (f : B) :
    point X y (res X y f) = y f := rfl

theorem action_exists (X : G.AlgebraAction B) (y : B →ₐ[K] K) (sep : G.separating) :
    ∃ W : G.AlgebraAction (Closed X y), X.Equivariant W (res X y) := by
  let S := LinearMap.ker (res X y).toLinearMap
  have h : Symbol.Weights.Stable X.rep.onPoints S := by
    intro g f hf
    rw [X.act_rep]
    apply (res_zero _ _ _).mpr
    rw [orbitAt_act,(res_zero _ _ f).mp hf,map_zero]
  apply AlgebraAction.exists_of_surjective _ _ (res_surj X y)
  intro u f hf
  exact Representation.stable_of_points sep X.rep S h hf u

def action (X : G.AlgebraAction B) (y : B →ₐ[K] K) (sep : G.separating) :
    G.AlgebraAction (Closed X y) := (action_exists X y sep).choose

theorem model (X : G.AlgebraAction B) (y : B →ₐ[K] K) (sep : G.separating) :
    Model X y (action X y sep) (point X y) (res X y) := by
  have he : X.Equivariant (action X y sep) (res X y) := (action_exists X y sep).choose_spec
  refine ⟨res_surj X y,he,point_res X y,?_⟩
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨f,rfl⟩ := res_surj X y b
  rw [compare_pull sep he (point_res X y)] at hb
  exact (res_zero _ _ f).mpr hb

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem cone_model (s : G.Smooth) {x : G.lie} (hx : G.rsq x = 0) :
    Model (G.coneAction s) (coneEval x hx) (closureAction s hx) (atRep hx) (quotient hx) := by
  have he : (G.coneAction s).Equivariant (closureAction s hx) (quotient hx) :=
    @CharTwo.AstraSprint.Orbit.closure_equivariant K A _ _ _ _ _ _ G x s hx
  refine ⟨quotient_surjective hx,he,atRep_quotient hx,?_⟩
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨f,rfl⟩ := quotient_surjective hx b
  rw [compare_pull (G.separating_of_smooth s) he (atRep_quotient hx)] at hb
  exact (quotient_orbit_iff s hx f).mpr fun g => by rw [hb,map_zero]

end
end PhaseTwo.Orbit
