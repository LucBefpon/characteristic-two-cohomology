import PhaseTwo.RepDMatched

/-!
# Principal charts around every paired orbit point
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

def MatchedOrbitCharts (X : G.AlgebraAction B) (x : B →ₐ[K] K)
    (Y : G.AlgebraAction C) (y : C →ₐ[K] K) : Prop :=
  ∀ g : G.Point K, ∃ s ∈ charts (X.orbitAt x), ∃ t ∈ charts (Y.orbitAt y),
    g.eval (X.orbitAt x s) ≠ 0 ∧ g.eval (Y.orbitAt y t) ≠ 0 ∧
      MatchedOpens (X.orbitAt x) (Y.orbitAt y) s t

theorem MatchedOpens.symm {i : B →ₐ[K] A} {j : C →ₐ[K] A} {s : B} {t : C}
    (h : MatchedOpens i j s t) : MatchedOpens j i t s := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,?_⟩
  intro D _ _ u
  refine ⟨(he D u).1.symm,fun ht hs => ?_⟩
  rw [← (he D u).2 hs ht]
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]

theorem MatchedOrbitCharts.symm (h : MatchedOrbitCharts X x Y y) :
    MatchedOrbitCharts Y y X x := by
  intro g
  obtain ⟨s,hs,t,ht,h₁,h₂,e⟩ := h g
  exact ⟨t,ht,s,hs,h₂,h₁,e.symm⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem MatchedOrbitCharts.regular (red : G.Reductive)
    (h : MatchedOrbitCharts X x Y y) : orbit_regular X x Y y := by
  obtain ⟨s,_,t,_,_,ht,e,he⟩ := h 1
  have hu : IsUnit (y t) := by
    rw [← Y.orbit_counit y t]
    exact isUnit_iff_ne_zero.mpr ht
  apply regular_of_localization red hu (e.toAlgHom.comp (loc K s))
  intro g hg
  have hs := (he K g.eval).1.mpr hg
  rw [← AlgHom.comp_assoc,(he K g.eval).2 hs hg,loc_eval]

variable [Algebra.FiniteType K C]

theorem clear_on_basic (red : G.Reductive) (hi : Function.Injective (X.orbitAt x))
    (h : orbit_regular Y y X x) (g : G.Point K) :
    ∃ p : B, g.eval (X.orbitAt x p) ≠ 0 ∧ BasicOn (X.orbitAt x) p ∧
      ∀ c, Y.orbitAt y c ∈ clearedDomain (X.orbitAt x) p := by
  let := red.domain
  let := Function.Injective.isDomain _ hi
  obtain ⟨s,hs,hs'⟩ := generic_basis (X.orbitAt x)
  obtain ⟨z,hz⟩ : ∃ z : G.Point K, z.eval (X.orbitAt x s) ≠ 0 := by
    by_contra! hz
    exact hs (hi (G.separating_of_reduced fun a => by rw [hz,map_zero,map_zero]))
  let l := g*z⁻¹
  have hn : g.eval (X.orbitAt x (X.act l s)) ≠ 0 := by
    change G.regular (X.orbitAt x (X.act l s)) g ≠ 0
    rw [X.orbitAt_act,G.regular_left,show l⁻¹*g = z by
      rw [show l = g*z⁻¹ from rfl,mul_inv_rev,inv_inv,inv_mul_cancel_right]]
    exact hz
  obtain ⟨p,hp,hc⟩ := joint_denominator (i := X.orbitAt x) (j := Y.orbitAt y) g.eval (h g)
  exact ⟨X.act l s * p,by rw [map_mul,map_mul]; exact mul_ne_zero hn hp,
    (basic_translate X x hs' l).mul _, fun c => cleared_mono (dvd_mul_left _ _) (hc c)⟩

variable [Algebra.FiniteType K B]

theorem matched_charts (red : G.Reductive)
    (hi : Function.Injective (X.orbitAt x)) (hj : Function.Injective (Y.orbitAt y))
    (h : orbit_regular X x Y y ∧ orbit_regular Y y X x) : MatchedOrbitCharts X x Y y := by
  let := red.domain
  intro g
  obtain ⟨p,hp,hp',h₁⟩ := clear_on_basic red hi h.2 g
  obtain ⟨q,hq,hq',h₂⟩ := clear_on_basic red hj h.1 g
  obtain ⟨s,hs⟩ := common_denom (j := Y.orbitAt y) (h₁ q)
  obtain ⟨t,ht⟩ := common_denom (j := X.orbitAt x) (h₂ p)
  have hv : g.eval (X.orbitAt x p * Y.orbitAt y q) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hp hq
  have hs' := ((hs.test g.eval).mpr (isUnit_iff_ne_zero.mpr hv)).ne_zero
  have ht' := ((ht.test g.eval).mpr (isUnit_iff_ne_zero.mpr
    (by rw [mul_comm]; exact hv))).ne_zero
  have hd : X.orbitAt x p * Y.orbitAt y q ≠ 0 := fun e => hv (by rw [e,map_zero])
  refine ⟨s,?_,t,?_,hs',ht',matched_of_clear hi hj hd h₁ h₂ hs ht⟩
  · have h₃ : X.orbitAt x s ≠ 0 := fun e => hs' (by rw [e,map_zero])
    refine ⟨fun e => h₃ (by rw [e,map_zero]),FreeOn.of_basis _ _ h₃ ?_⟩
    obtain ⟨a,ha⟩ := hs.1
    rw [ha]
    exact hp'.mul _
  have h₃ : Y.orbitAt y t ≠ 0 := fun e => ht' (by rw [e,map_zero])
  refine ⟨fun e => h₃ (by rw [e,map_zero]),FreeOn.of_basis _ _ h₃ ?_⟩
  obtain ⟨a,ha⟩ := ht.1
  rw [ha]
  exact hq'.mul _

end PhaseTwo.Rep
