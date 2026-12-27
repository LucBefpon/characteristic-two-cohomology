import CharTwo.MiddleRay
import CharTwo.CartanBound

/-!
# Integrality over a highest orbit, with the power recorded

Use a single translated big cell for each valuation. Multiplication
by the dual highest coefficient puts the ratio in the self-dual
Cartan algebra, where polynomial finiteness on the cell controls it.
The variable X records the degree along the ray, independently of
any central torus or index of the character lattice.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


open Polynomial
variable [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]
  (h : q.parameters.RootSpaces) (hc : F.T.SelfCentralizing) (hr : d.NoDouble)

section
variable {L : Type} [Field L] [Algebra K L] (j : A →ₐ[K] L) (hj : Function.Injective j)
  (V : Subalgebra K L) (hv : ∀ z : L, z ∈ V ∨ z⁻¹ ∈ V)
include h hc hr hj hv

theorem bounded_orbit (ha : d.Dominant a) (hx : x ∈ d.inducedSpace a)
    {r s : A} (hl : F.Minor a r) (hm : F.Minor (-d.w₀ a) s) :
    ∃ g : G.Point K, j x / j (Arc.leftPull g r) ∈ V := by
  let w := q.rhoIndex h
  obtain ⟨g,hg⟩ := translate_maximum j hj V hv (q.topSection_ne w) G
  let k := j.comp (Arc.leftPull g)
  have hk : Function.Injective k := hj.comp (Arc.leftPull_injective g)
  have hb (b : d.roots) : k (q.testSection w b) / k (q.topSection w) ∈ V := by
    have he := hg (g*(q.parameters.root _ b.property).n)
    rw [Arc.leftPull_mul,AlgHom.comp_apply] at he
    exact he
  let i : d.Λ := ⟨_,q.pair_mem ha⟩
  have htop : r*s = q.topSection i :=
    q.topSection_unique i ((hl.mul hm).induced q.separates) (on_upper_minor (hl.mul hm))
  have hz : Arc.leftPull g⁻¹ x * s ∈ d.inducedSpace i.val :=
    inducedSpace_mul (d.inducedSpace_stable _ _ _ hx) (hm.induced q.separates)
  have he := q.bound_ratios k hk h hc hr V hv hb (i := i) hz
  rw [← htop,map_mul,map_mul,mul_div_mul_right _ _ ((map_ne_zero_iff k hk).mpr hm.nonzero)] at he
  have hs : k (Arc.leftPull g⁻¹ x) = j x := by
    rw [show k = _ from rfl,AlgHom.comp_apply,← AlgHom.comp_apply (Arc.leftPull g),
      ← Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one,AlgHom.id_apply]
  rw [hs] at he
  exact ⟨g,he⟩

end

include h hc hr

theorem ray_integral (ha : d.Dominant a) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) (hxn : x ≠ 0) (hyn : y ≠ 0) :
    IsIntegral (q.ray h a y).algebra (C x * X) := by
  let D := (q.ray h a y).algebra
  let L := FractionRing A[X]
  let j := IsScalarTower.toAlgHom K A[X] L
  have hj : Function.Injective j := IsFractionRing.injective A[X] L
  apply RingHom.IsIntegralElem.of_map (g := j.toRingHom) hj
  change IsIntegral D (j (C x * X))
  apply Valuative.integral
  intro V hv
  obtain ⟨r,hr'⟩ := q.normalized_minor hx hxn
  obtain ⟨s,hs⟩ := q.normalized_minor hy hyn
  obtain ⟨g,hg⟩ := q.bounded_orbit h hc hr (j.comp CAlgHom) (hj.comp C_injective)
    (V.restrictScalars K) hv ha hx hr' hs
  have hu : j (C (Arc.leftPull g r) * X) ∈ V :=
    V.algebraMap_mem ⟨_,q.ray_generator h hr' hy g⟩
  have hz : j (C (Arc.leftPull g r)) ≠ 0 :=
    (map_ne_zero_iff j hj).mpr ((map_ne_zero_iff C C_injective).mpr
      ((map_ne_zero_iff _ (Arc.leftPull_injective g)).mpr hr'.nonzero))
  change j (C x) / j (C (Arc.leftPull g r)) ∈ V at hg
  have he := V.mul_mem hg hu
  rwa [map_mul _ _ X,← mul_assoc,div_mul_cancel₀ _ hz,← map_mul] at he

theorem fixed_shift (ha : d.Dominant a) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) (hxn : x ≠ 0) (hyn : y ≠ 0) :
    ∃ k : ℕ, ∀ n : ℕ, q.Lifts (k • d.rootSum + n • a) (x^n) (y^n) :=
  q.uniform h ha hx hy hyn (q.ray_integral h hc hr ha hx hy hxn hyn)

end
end CharTwo.AffineGroup.Flag.Data.SectionData
