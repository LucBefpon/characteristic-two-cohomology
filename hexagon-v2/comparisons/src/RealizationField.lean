import CharTwo.LocalSmoothGroup
import PhaseTwo.OrbitFieldGradedLocalSmoothOpen
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Taylor

/-! # A coefficient field for a square-zero extension in characteristic zero

Choose a maximal subalgebra on which reduction is injective. Inverting
denominators makes it a field. A lift of one more residue class satisfies
its minimal polynomial after a single correction by its derivative.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open Polynomial CharTwo.Local.Thickening
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K R F : Type} [Field K] [CommRing R] [Algebra K R] [Field F] [Algebra K F]
  {p : R →ₐ[K] F}

def faithfulReduction (p : R →ₐ[K] F) (D : Subalgebra K R) : Prop :=
  ∀ x ∈ D, p x = 0 → x = 0

theorem maximalReduction (p : R →ₐ[K] F) : ∃ D, Maximal (faithfulReduction p) D := by
  let W := {D | faithfulReduction p D}
  have hb : (Algebra.ofId K R).range ∈ W := by
    rintro _ ⟨x,rfl⟩ hx
    change p (algebraMap K R x) = 0 at hx
    rw [AlgHom.commutes] at hx
    exact (congrArg (algebraMap K R) ((map_eq_zero_iff _ (algebraMap K F).injective).mp hx)).trans
      (map_zero _)
  have hub : ∀ c ⊆ W, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ E ∈ W, ∀ z ∈ c, z ≤ E := by
    intro c hc hchain y hy
    let E : Subalgebra K R := {
      carrier := {u | ∃ D ∈ c, u ∈ D}
      one_mem' := ⟨y,hy,y.one_mem⟩
      zero_mem' := ⟨y,hy,y.zero_mem⟩
      algebraMap_mem' a := ⟨y,hy,y.algebraMap_mem a⟩
      add_mem' := by
        rintro a b ⟨D,hD,ha⟩ ⟨B,hB,hb⟩
        obtain ⟨P,hP,h₁,h₂⟩ := hchain.directedOn D hD B hB
        exact ⟨P,hP,P.add_mem (h₁ ha) (h₂ hb)⟩
      mul_mem' := by
        rintro a b ⟨D,hD,ha⟩ ⟨B,hB,hb⟩
        obtain ⟨P,hP,h₁,h₂⟩ := hchain.directedOn D hD B hB
        exact ⟨P,hP,P.mul_mem (h₁ ha) (h₂ hb)⟩ }
    refine ⟨E,?_,fun D hd _ ha => ⟨D,hd,ha⟩⟩
    rintro x ⟨D,hd,hx⟩ he
    exact hc hd x hx he
  obtain ⟨D,_,h⟩ := zorn_le_nonempty₀ W hub _ hb
  exact ⟨D,h⟩

theorem maximalField (hp : Function.Surjective p) (hz : Small p)
    {D : Subalgebra K R} (h : Maximal (faithfulReduction p) D) : IsField D := by
  let E : Subalgebra K R := {
    carrier := {x | ∃ t ∈ D, p t ≠ 0 ∧ t*x ∈ D}
    one_mem' := ⟨1,D.one_mem,by simp,by simp⟩
    zero_mem' := ⟨1,D.one_mem,by simp,by simp⟩
    algebraMap_mem' c := ⟨1,D.one_mem,by simp,by simp⟩
    add_mem' := by
      rintro a b ⟨t,ht,hpt,ha⟩ ⟨s,hs,hps,hb⟩
      refine ⟨t*s,D.mul_mem ht hs,by rw [map_mul]; exact mul_ne_zero hpt hps,?_⟩
      rw [show t*s*(a+b) = s*(t*a)+t*(s*b) by ring]
      exact D.add_mem (D.mul_mem hs ha) (D.mul_mem ht hb)
    mul_mem' := by
      rintro a b ⟨t,ht,hpt,ha⟩ ⟨s,hs,hps,hb⟩
      exact ⟨t*s,D.mul_mem ht hs,by rw [map_mul]; exact mul_ne_zero hpt hps,
        by rw [mul_mul_mul_comm]; exact D.mul_mem ha hb⟩ }
  have hE : faithfulReduction p E := by
    rintro x ⟨t,_,ht,hx⟩ he
    apply (OrbitFieldGradedLocal.unit_small hp hz (isUnit_iff_ne_zero.mpr ht)).mul_right_inj.mp
    rw [mul_zero]
    exact h.1 _ hx (by rw [map_mul,he,mul_zero])
  have he := h.2 hE (fun x hx => ⟨1,D.one_mem,by simp,by simpa⟩)
  have hnt : Nontrivial R := p.toRingHom.domain_nontrivial
  refine ⟨exists_pair_ne D,mul_comm,?_⟩
  intro a ha
  have ha' : p a ≠ 0 := fun h0 => ha (Subtype.ext (h.1 _ a.property h0))
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (OrbitFieldGradedLocal.unit_small hp hz (isUnit_iff_ne_zero.mpr ha'))
  exact ⟨⟨b,he ⟨a,a.property,ha',by rw [hb];exact D.one_mem⟩⟩,Subtype.ext hb⟩

/-- A Newton correction, including the transcendental case where
the minimal polynomial is zero. -/
theorem liftElement [CharZero K] (hp : Function.Surjective p) (hz : Small p) (x : F) :
    ∃ y : R, p y = x ∧ aeval y (minpoly K x) = 0 := by
  obtain ⟨r,rfl⟩ := hp x
  by_cases hi : IsIntegral K (p r)
  · let q := minpoly K (p r)
    have hr : p (aeval r q) = 0 := by rw [← aeval_algHom_apply]; exact minpoly.aeval _ _
    have hd : p (aeval r q.derivative) ≠ 0 := by
      rw [← aeval_algHom_apply]
      exact (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (OrbitFieldGradedLocal.unit_small hp hz (isUnit_iff_ne_zero.mpr hd))
    let t := -(b * aeval r q)
    have ht : p t = 0 := by rw [show t = _ from rfl,map_neg,map_mul,hr,mul_zero,neg_zero]
    refine ⟨r+t,by rw [map_add,ht,add_zero],?_⟩
    change aeval (r+t) q = 0
    rw [aeval_add_of_sq_eq_zero _ _ _ (by rw [pow_two];exact hz _ _ ht ht)]
    rw [show t = _ from rfl,mul_neg,← mul_assoc,hb,one_mul,add_neg_cancel]
  exact ⟨r,rfl,by rw [minpoly.eq_zero hi,map_zero]⟩

theorem fieldSection [CharZero K] (hp : Function.Surjective p) (hz : Small p) :
    ∃ s : F →ₐ[K] R, p.comp s = AlgHom.id K F := by
  obtain ⟨D,h⟩ := maximalReduction p
  let f := p.comp D.val
  have hinj : Function.Injective f := by
    intro x y he
    exact sub_eq_zero.mp (Subtype.ext (h.1 _ (x-y).property (by
      change f (x-y) = 0
      rw [map_sub,he,sub_self])))
  have surj : Function.Surjective f := by
    let := (maximalField hp hz h).toField
    let := f.toRingHom.toAlgebra
    let : CharZero D := Algebra.charZero_of_charZero K D
    let q : R →ₐ[D] F := { p.toRingHom with commutes' := fun _ => rfl }
    intro x
    obtain ⟨y,hy,hm⟩ := liftElement (p := q) hp hz x
    let E := (Algebra.adjoin D ({y} : Set R)).restrictScalars K
    have he : faithfulReduction p E := by
      intro a ha ha'
      obtain ⟨b,rfl⟩ := Algebra.adjoin_mem_exists_aeval D y ha
      have e : aeval x b = 0 := by rw [← hy,aeval_algHom_apply]; exact ha'
      exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd D x e) hm
    have hle : D ≤ E := fun a ha =>
      (Algebra.adjoin D ({y} : Set R)).algebraMap_mem ⟨a,ha⟩
    exact ⟨⟨y,h.2 he hle (Algebra.self_mem_adjoin_singleton D y)⟩,hy⟩
  let e := AlgEquiv.ofBijective f ⟨hinj,surj⟩
  exact ⟨D.val.comp e.symm.toAlgHom,AlgHom.ext fun x => e.apply_symm_apply x⟩

#print axioms fieldSection
end PhaseTwo.Manuscript.Forms.Realization
