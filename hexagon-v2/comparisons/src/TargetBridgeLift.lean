import TargetBridgeChart
import TargetBridgeHom

/-! Construct an actual morphism from the coordinate map. First lift
to local rings. Then check regularity by representing sections locally,
shrinking when the denominator becomes a unit. -/
namespace TargetBridge
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem lift_local {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (u : R →ₐ[K] B) (v : R →ₐ[K] C) (p : PrimeSpectrum R)
    (hu : letI := u.toRingHom.toAlgebra; IsLocalization.AtPrime B p.asIdeal)
    (hv : ∀ r, IsUnit (v r) ↔ r ∉ p.asIdeal) :
    ∃! a : B →ₐ[K] C, IsLocalHom a ∧ ∀ r, a (u r) = v r := by
  let := u.toRingHom.toAlgebra
  let : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun k => (u.commutes k).symm
  let : IsLocalization.AtPrime B p.asIdeal := hu
  have un (b : p.asIdeal.primeCompl) : IsUnit (v b) := (hv _).mpr b.property
  let a : B →ₐ[K] C := IsLocalization.liftAlgHom un
  have ha (r : R) : a (u r) = v r := IsLocalization.lift_eq _ _
  refine ⟨a, ⟨⟨fun t ht => ?_⟩, ha⟩, fun b hb => ?_⟩
  · obtain ⟨⟨r,d⟩, e⟩ := IsLocalization.surj p.asIdeal.primeCompl t
    change t * u d = u r at e
    have hr : IsUnit (v r) := by
      rw [← ha, ← e, map_mul, ha]
      exact ht.mul (un d)
    have hr' : IsUnit (u r) := IsLocalization.map_units B
      (⟨r,(hv r).mp hr⟩ : p.asIdeal.primeCompl)
    exact isUnit_of_mul_isUnit_left (e.symm ▸ hr')
  · have eq : b.toRingHom = a.toRingHom := by
      apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
      exact RingHom.ext fun r => (hb.2 r).trans (ha r).symm
    exact AlgHom.ext fun r => DFunLike.congr_fun eq r

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {P : LRS K Y} {S : LRS K Z} {U : Opens Y}

theorem regular_of_coords (u : R →ₐ[K] P.obj U) (v : R →ₐ[K] S.obj ⊤)
    (f : Z → Y) (hf : Continuous f) (m : ∀ z, f z ∈ U)
    (a : ∀ z, P.stalk (f z) →ₐ[K] S.stalk z)
    (e : ∀ z r, a z (P.germ (m z) (u r)) = S.germ (U := ⊤) (y := z) trivial (v r))
    (frac : ∀ z (t : P.stalk (f z)), ∃ r b : R,
      IsUnit (P.germ (m z) (u b)) ∧ t * P.germ (m z) (u b) = P.germ (m z) (u r))
    (V : Opens Y) (s : P.obj V) :
    ∃ t : S.obj (preimage hf V), ∀ z : Z, ∀ h : f z ∈ V,
      S.germ (U := preimage hf V) (y := z) h t = a z (P.germ h s) := by
  let w (x : preimage hf V) := a x.val (P.germ (U := V) (y := f x.val) x.property s)
  apply S.realize w
  intro x
  obtain ⟨r,b,hb,eq⟩ := frac x.val (P.germ (U := V) (y := f x.val) x.property s)
  have hu : IsUnit (S.germ (U := ⊤) (y := x.val) trivial (v b)) :=
    (e x.val b) ▸ (hb.map (a x.val))
  obtain ⟨B,hx,j,un⟩ := S.unit_near _ _ hu
  let i₁ : V ⊓ U ≤ V := inf_le_left
  let i₂ : V ⊓ U ≤ U := inf_le_right
  have h : f x.val ∈ V ⊓ U := ⟨x.property, m _⟩
  have he : P.germ h (P.res i₁ s * P.res i₂ (u b)) = P.germ h (P.res i₂ (u r)) := by
    rw [map_mul, P.germ_res, P.germ_res, P.germ_res]
    exact eq
  obtain ⟨W,hx',l,k,hle⟩ := P.eq h h _ _ he
  rw [map_mul, P.comp, P.comp, P.comp] at hle
  let D := preimage hf W ⊓ B
  let d : D ≤ preimage hf V := inf_le_left.trans (preimage_le hf (l.trans i₁))
  let q : D ≤ B := inf_le_right
  obtain ⟨b',inv⟩ := un.exists_left_inv
  refine ⟨D,⟨hx',hx⟩,d,S.res (q.trans j) (v r) * S.res q b',?_⟩
  intro z hz
  have hw : f z ∈ W := hz.1
  have hg := congrArg (P.germ hw) hle
  rw [map_mul,P.germ_res,P.germ_res,P.germ_res] at hg
  have hz' : z ∈ B := hz.2
  have hi := congrArg (S.germ hz') inv
  rw [map_mul,S.germ_res,map_one] at hi
  have hq := congrArg (a z) hg
  rw [map_mul, e z, e z] at hq
  rw [map_mul,S.germ_res,S.germ_res,← hq, mul_assoc, mul_comm _ (S.germ hz' b'), hi, mul_one]

#print axioms lift_local
#print axioms regular_of_coords

end
end TargetBridge
