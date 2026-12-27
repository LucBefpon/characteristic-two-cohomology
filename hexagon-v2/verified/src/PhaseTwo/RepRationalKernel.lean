import PhaseTwo.RepRational

/-!
# The infinitesimal inclusion from a dominant rational map

Match the open Borel orbits and clear each denominator in the
coordinate ring of G. This avoids any smoothness assumption about
the stabilizers.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

theorem extend_identity (red : G.Reductive) {s a b : A} (hs : s ≠ 0)
    (he : ∀ g : G.Point K, g.eval s ≠ 0 → g.eval a = g.eval b) : a = b := by
  let := red.domain
  apply mul_left_cancel₀ hs
  apply G.separating_of_smooth red.smooth
  intro g
  rw [map_mul,map_mul]
  by_cases h : g.eval s = 0
  · rw [h,zero_mul,zero_mul]
  rw [he g h]

theorem regular_of_localization (red : G.Reductive) {s : C} (hy : IsUnit (y s))
    (f : B →ₐ[K] Localization.Away s)
    (hf : ∀ (g : G.Point K) (h : IsUnit ((g.eval.comp (Y.orbitAt y)) s)),
      (awayLiftAlgHom (g.eval.comp (Y.orbitAt y)) h).comp f = g.eval.comp (X.orbitAt x)) :
    orbit_regular X x Y y := by
  have hs : Y.orbitAt y s ≠ 0 := fun h => hy.ne_zero
    ((Y.orbit_counit y _).symm.trans (by rw [h,map_zero]))
  apply orbit_regular_of_point 1
  intro b
  obtain ⟨⟨a,⟨_,⟨k,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers s) (f b)
  refine ⟨a,s ^ k,?_,?_⟩
  · change G.ε (Y.orbitAt y (s ^ k)) ≠ 0
    rw [Y.orbit_counit,map_pow]
    exact pow_ne_zero _ hy.ne_zero
  apply extend_identity red hs
  intro g hg
  have h : IsUnit ((g.eval.comp (Y.orbitAt y)) s) := isUnit_iff_ne_zero.mpr hg
  have h' := congrArg (awayLiftAlgHom (g.eval.comp (Y.orbitAt y)) h) he
  rw [map_mul,awayLiftAlgHom_algebraMap,awayLiftAlgHom_algebraMap] at h'
  rw [map_mul,← AlgHom.comp_apply,← hf g h]
  exact h'

theorem rational_borel_kernel (red : G.Reductive) [Algebra.FiniteType K B]
    (hx : X.BorelDetects x F) (hy : Y.BorelDetects y F)
    (h : DominantEquivariantRationalMap X Y) :
    ∃ b ∈ F.plus, ∃ c ∈ F.plus,
      (Y.orbitDifferential (c.eval.comp (Y.orbitAt y))).ker ≤
        (X.orbitDifferential (b.eval.comp (X.orbitAt x))).ker := by
  let := red.domain
  let := Function.Injective.isDomain _ hy.injective
  obtain ⟨s,hs,f,hf,hreg⟩ := h
  obtain ⟨t,ht,hopen⟩ := borel_orbit_open_of_detects hx
  obtain ⟨⟨a,⟨_,⟨k,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers s) (f t)
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    have hu : IsUnit (algebraMap C (Localization.Away s) (s ^ k)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit s).pow k
    exact ht (hf ((hu.mul_left_eq_zero.mp he).trans (map_zero f).symm))
  have hn : ¬ ∀ c ∈ F.plus, c.eval (Y.orbitAt y (s * a)) = 0 :=
    fun h => mul_ne_zero hs ha (hy _ h)
  push Not at hn
  obtain ⟨c,hc,hn⟩ := hn
  let p := c.eval.comp (Y.orbitAt y)
  change p (s * a) ≠ 0 at hn
  rw [map_mul] at hn
  have hp : IsUnit (p s) := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)
  let q := (awayLiftAlgHom p hp).comp f
  have hq : q t ≠ 0 := by
    have h' := congrArg (awayLiftAlgHom p hp) he
    rw [map_mul,awayLiftAlgHom_algebraMap,awayLiftAlgHom_algebraMap] at h'
    change q t * p (s ^ k) = p a at h'
    intro hz
    rw [hz,zero_mul] at h'
    exact right_ne_zero_of_mul hn h'.symm
  obtain ⟨b,hb,hb'⟩ := hopen q hq
  refine ⟨b,hb,c,hc,?_⟩
  rw [← hb']
  apply orbit_regular_kernel
  apply regular_of_localization red hp f
  intro g hg
  have hh : IsUnit (Y.point p g⁻¹ s) := by
    have e := Y.orbitAt_comp p g
    change g.eval.comp (Y.orbitAt p) = Y.point p g⁻¹ at e
    rw [← e]
    exact hg
  have h' := hreg K p hp g⁻¹ hh
  rw [X.orbitAt_comp]
  have e : g.eval.comp (Y.orbitAt p) = Y.point p g⁻¹ := Y.orbitAt_comp p g
  change (awayLiftAlgHom (g.eval.comp (Y.orbitAt p)) hg).comp f = X.point q g⁻¹
  exact (congrArg (fun z : Localization.Away s →ₐ[K] K => z.comp f)
    (show awayLiftAlgHom (g.eval.comp (Y.orbitAt p)) hg = awayLiftAlgHom (Y.point p g⁻¹) hh
      from by congr 1)).trans h'


end PhaseTwo.Rep
