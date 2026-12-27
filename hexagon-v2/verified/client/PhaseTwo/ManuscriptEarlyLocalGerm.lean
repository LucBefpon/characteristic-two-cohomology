import CharTwo.LocalSmoothGeneric
import PhaseTwo.RepJetReduced

/-! # Regular germs and normalized square denominators at a rational point -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Germ
variable (p : A →ₐ[K] K)

local instance : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p

abbrev Den : Submonoid A := (RingHom.ker p).primeCompl
abbrev RingAt := Localization (Den p)
abbrev η := IsScalarTower.toAlgHom K A (RingAt p)

def eval : RingAt p →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := Den p) (f := p)
    (fun s => isUnit_iff_ne_zero.mpr (show p s ≠ 0 from s.property))

theorem eval_η (a : A) : eval p (η p a) = p a := by
  change eval p (algebraMap A (RingAt p) a) = _
  rw [eval,IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]; rfl

theorem η_unit {a : A} (ha : p a ≠ 0) : IsUnit (η p a) :=
  IsLocalization.map_units (RingAt p) (⟨a,ha⟩ : Den p)

theorem η_injective [IsDomain A] : Function.Injective (η p) := by
  apply IsLocalization.injective (M := Den p)
  intro a ha
  exact mem_nonZeroDivisors_of_ne_zero fun h => (show p a ≠ 0 from ha) (h ▸ map_zero p)

theorem numerator (x : RingAt p) :
    ∃ d a : A, p d = 1 ∧ η p d ^ 2 * x = η p a := by
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (Den p) x
  change x * η p b.val = η p a at h
  let c := algebraMap K A (p b.val)⁻¹
  have hc : p (c*b.val) = 1 := by
    rw [map_mul,show c = _ from rfl,p.commutes,Algebra.algebraMap_self_apply,
      inv_mul_cancel₀ (show p b.val ≠ 0 from b.property)]
  refine ⟨c*b.val,c^2*b.val*a,hc,?_⟩
  rw [map_mul,map_mul,map_mul,map_pow,← h]
  ring

theorem unit {a : RingAt p} (ha : eval p a ≠ 0) : IsUnit a := by
  obtain ⟨d,b,hd,hb⟩ := numerator p a
  have h : p b ≠ 0 := by
    rw [← eval_η,← hb,map_mul,map_pow,eval_η,hd,one_pow,one_mul]
    exact ha
  exact isUnit_of_mul_isUnit_right (show IsUnit (η p d ^ 2 * a) by rw [hb]; exact η_unit p h)

theorem common_finset {ι : Type} (x : ι → RingAt p) (s : Finset ι) :
    ∃ d : A, p d = 1 ∧ ∀ i ∈ s, ∃ a, η p d ^ 2 * x i = η p a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,map_one _,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨b,a,hb,ha⟩ := numerator p (x i)
    refine ⟨d*b,by rw [map_mul,hd,hb,one_mul],?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with eq|hj
    · subst j
      exact ⟨d^2*a,by rw [map_mul,mul_pow,mul_assoc,ha,map_mul,map_pow]⟩
    · obtain ⟨c,hc⟩ := h j hj
      exact ⟨b^2*c,by rw [mul_comm d,map_mul,mul_pow,mul_assoc,hc,map_mul,map_pow]⟩

theorem common {ι : Type} [Finite ι] (x : ι → RingAt p) :
    ∃ (d : A) (a : ι → A), p d = 1 ∧ ∀ i, η p d ^ 2 * x i = η p (a i) := by
  let := Fintype.ofFinite ι
  obtain ⟨d,h,h'⟩ := common_finset p x Finset.univ
  choose a ha using fun i => h' i (Finset.mem_univ i)
  exact ⟨d,a,h,ha⟩

end Germ

end
end PhaseTwo.Manuscript.Local
