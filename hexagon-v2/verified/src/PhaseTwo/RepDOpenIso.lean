import PhaseTwo.RepDOpenProjection

/-!
# Isomorphisms of the open orbits

An isomorphism matching the prescribed correspondence on ground points
suffices. Conversely we obtain inverse morphisms on all affine tests
that match the correspondence on the full quotient projections.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
open _root_.PhaseTwo.Chart CharTwo.OrbitOpen
open CharTwo.AffineGroup.AlgebraAction

variable {G : AffineGroup K A} {X : G.AlgebraAction B} {x : B →ₐ[K] K}
    {Y : G.AlgebraAction C} {y : C →ₐ[K] K}


def orbit_inverse (p : Morphism (orbit Y y) (orbit X x))
    (q : Morphism (orbit X x) (orbit Y y)) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (v : (orbit Y y).obj S), q.app (p.app v) = v

def MarkedOrbitIso (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) : Prop :=
  ∃ (p : Morphism (orbit Y y) (orbit X x)) (q : Morphism (orbit X x) (orbit Y y)),
    orbit_inverse p q ∧ orbit_inverse q p ∧ marked_at_ground p

def TestOrbitIso (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) : Prop :=
  ∃ (p : Morphism (orbit Y y) (orbit X x)) (q : Morphism (orbit X x) (orbit Y y)),
    orbit_inverse p q ∧ orbit_inverse q p ∧ marked_at_tests p ∧ marked_at_tests q

theorem chart_at_base (hy : Covers (Y.orbitAt y) (charts (Y.orbitAt y))) :
    ∃ s ∈ charts (Y.orbitAt y), IsUnit (y s) := by
  by_contra! he
  have hm : Ideal.span ((G.ε.comp (Y.orbitAt y)) '' charts (Y.orbitAt y)) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    change G.ε (Y.orbitAt y s) = 0
    rw [Y.orbit_counit]
    exact not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr (he s hs))
  exact top_ne_bot ((hy.comp G.ε).symm.trans (le_bot_iff.mp hm))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem regular_of_open_map (red : G.Reductive)
    (hy : Covers (Y.orbitAt y) (charts (Y.orbitAt y)))
    {p : Morphism (orbit Y y) (orbit X x)} (hp : marked_at_ground p) :
    orbit_regular X x Y y := by
  obtain ⟨s,hs,h₁⟩ := chart_at_base hy
  let v : (orbit Y y).obj (Localization.Away s) :=
    ⟨loc K s,Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨s,hs,rfl⟩) (loc_unit K s)⟩
  apply regular_of_localization red h₁ (p.app v).val
  intro g h
  let u := awayLiftAlgHom (g.eval.comp (Y.orbitAt y)) h
  exact (congrArg Subtype.val (p.nat u v)).trans
    (hp g ((orbit Y y).map u v) (loc_eval h))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem TestOrbitIso.ground (h : TestOrbitIso X x Y y) : MarkedOrbitIso X x Y y := by
  obtain ⟨p,q,hp,hq,h,_⟩ := h
  exact ⟨p,q,hp,hq,h K⟩

theorem MarkedOrbitIso.regular (red : G.Reductive)
    (hi : Function.Injective (X.orbitAt x)) (hj : Function.Injective (Y.orbitAt y))
    (h : MarkedOrbitIso X x Y y) : orbit_regular X x Y y ∧ orbit_regular Y y X x := by
  obtain ⟨p,q,hp,_,hm⟩ := h
  have hx := orbit_cover X x red hi
  have hy := orbit_cover Y y red hj
  refine ⟨regular_of_open_map red hy hm,regular_of_open_map red hx (p := q) ?_⟩
  intro g v hv
  let u := (projection Y y hy).app g
  have he : p.app u = v := Subtype.ext ((hm g u rfl).trans hv.symm)
  rw [← he,hp K]
  rfl

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem test_orbit_iso (red : G.Reductive)
    (hi : Function.Injective (X.orbitAt x)) (hj : Function.Injective (Y.orbitAt y))
    (h : orbit_regular X x Y y ∧ orbit_regular Y y X x) :
    TestOrbitIso X x Y y := by
  have hx := OrbitOpen.quotient X x red hi
  have hy := OrbitOpen.quotient Y y red hj
  obtain ⟨p,hp,_⟩ := open_correspondence hx hy h.1
  obtain ⟨q,hq,_⟩ := open_correspondence hy hx h.2
  exact ⟨p,q,fun _ _ _ u => open_inverse hy.cover hp hq u,
    fun _ _ _ u => open_inverse hx.cover hq hp u,marked_of_projection hp,marked_of_projection hq⟩

end PhaseTwo.Rep
