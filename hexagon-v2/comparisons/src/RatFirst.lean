import RatResolution
import CharTwo.BarAlternateFirst

/-!
# The fixed-vector quotient maps onto the actual summands of Theorem A

Composition is checked on fixed representatives. A lift of the first
cycle acts on the second vector, without choosing any representatives
for intermediate cohomology classes.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

namespace TermsFixed
variable [Module.Finite K A] (J : RationalTerms G) {p q : ℕ}
local notation "ε" => Dual.augmentation G

theorem cycle_ext {x y : J.model.Z q}
    (h : x.val (generator ε) = y.val (generator ε)) : x = y := by
  apply Subtype.ext
  apply LinearMap.ext
  intro c
  rw [← generator_smul ε c, x.val.map_smul_of_tower, y.val.map_smul_of_tower, h]

/-- The fixed cocycle that is the image of the ground-field generator. -/
def unitCycle : (inv J).Z 0 :=
  ⟨⟨J.start (generator ε), by
    change (J.obj 0).rep.coact _ = _
    rw [J.start_rep _, trivial_coact, TensorProduct.map_tmul]
    rfl⟩, LinearMap.mem_ker.mpr (Subtype.ext (show J.d 0 (J.start _) = 0 from
      LinearMap.mem_ker.mp (J.exact₀ ▸ LinearMap.mem_range_self J.start _)))⟩

variable [CharP K 2]

/-- The operation induced by lifting a fixed cocycle to a chain map. -/
def cup (x : (inv J).H p) (y : (inv J).H q) : (inv J).H (p+q) :=
  (homCohomology J (p+q)).symm
    (J.model.product (homCohomology J p x) (homCohomology J q y))

def Lifts (z : (inv J).Z p) (F : J.model.cycles) : Prop :=
  J.model.Raises J.model F.val p ∧
  F.val (J.model.start (generator ε)) = J.inclusion p z.val.val

theorem lift_exists (z : (inv J).Z p) : ∃ F, Lifts J z F := by
  obtain ⟨F, hF, e⟩ := J.model.restrict_surjective (toCycles J p z)
  exact ⟨F, hF, (LinearMap.congr_fun (congrArg Subtype.val e) (generator ε)).trans
    (toCycles_one J z)⟩

theorem lift_eq {z : (inv J).Z p} {F : J.model.cycles} (h : Lifts J z F) :
    J.model.restrict F h.1 = toCycles J p z :=
  cycle_ext J (h.2.trans (toCycles_one J z).symm)

theorem lift_unit : Lifts J (unitCycle J) 1 := ⟨fun _ _ hx => hx, rfl⟩

theorem cup_lift (z : (inv J).Z p) (w : (inv J).Z q) (F : J.model.cycles)
    (h : Lifts J z F) :
    ∃ v : (inv J).Z (p+q),
      J.inclusion (p+q) v.val.val = F.val (J.inclusion q w.val.val) ∧
      cup J ((inv J).cls p z) ((inv J).cls q w) = (inv J).cls (p+q) v := by
  let t := J.model.post F h.1 (toCycles J q w)
  obtain ⟨v, hv⟩ := toCycles_bijective J (p+q) |>.surjective t
  refine ⟨v, ?_, ?_⟩
  · rw [← toCycles_one, hv, ← toCycles_one]
    rfl
  · apply (homCohomology J (p+q)).injective
    rw [cup, LinearEquiv.apply_symm_apply, homCohomology_cls, homCohomology_cls,
      homCohomology_cls, hv]
    exact J.model.product_lift _ _ F h.1 fun c =>
      LinearMap.congr_fun (congrArg Subtype.val (lift_eq J h)) c

theorem cup_eq_of_lift (z : (inv J).Z p) (w : (inv J).Z q) (v : (inv J).Z (p+q))
    (F : J.model.cycles) (h : Lifts J z F)
    (e : J.inclusion (p+q) v.val.val = F.val (J.inclusion q w.val.val)) :
    cup J ((inv J).cls p z) ((inv J).cls q w) = (inv J).cls (p+q) v := by
  obtain ⟨v', hv', h'⟩ := cup_lift J z w F h
  have : v' = v := Subtype.ext (Subtype.ext (J.inclusion_injective _ (hv'.trans e.symm)))
  exact h'.trans (congrArg ((inv J).cls _) this)

end TermsFixed

namespace First
open TermsFixed
variable [CharP K 2] [Algebra.FiniteType K A] (G : AffineGroup K A)
attribute [local instance] finite_first finite_dist
variable (J : RationalTerms G.firstGroup) {p q : ℕ}

/-- Every input sequence of rational injectives resolving k computes the
printed homogeneous summand via fixed vectors. -/
def toFirst (q : ℕ) : (inv J).H q ≃ₗ[K] G.FirstExtq q :=
  (homCohomology J q).trans (G.alternateHom J.model q).symm

theorem toFirst_val (x : (inv J).H q) :
    G.alternateExt J.model (toFirst G J q x).val =
      J.model.fromHom q (homCohomology J q x) := by
  rw [← G.alternateHom_apply]
  exact congrArg _ ((G.alternateHom J.model q).apply_symm_apply _)

theorem toFirst_lift (z : (inv J).Z p) (F : J.model.cycles) (h : Lifts J z F) :
    G.alternateExt J.model (toFirst G J p ((inv J).cls p z)).val = J.model.cls F := by
  rw [toFirst_val, homCohomology_cls, ← lift_eq J h, J.model.fromHom_restrict]

theorem toFirst_unit :
    (toFirst G J 0 ((inv J).cls 0 (unitCycle J))).val = 1 := by
  apply (G.alternateExt J.model).injective
  rw [toFirst_lift G J _ 1 (lift_unit J), map_one, map_one]

theorem toFirst_cup (x : (inv J).H p) (y : (inv J).H q) :
    (toFirst G J (p+q) (cup J x y)).val =
      (toFirst G J p x).val * (toFirst G J q y).val := by
  apply (G.alternateExt J.model).injective
  have h : homCohomology J (p+q) (cup J x y) =
      J.model.product (homCohomology J p x) (homCohomology J q y) :=
    (homCohomology J (p+q)).apply_symm_apply _
  exact (toFirst_val G J (cup J x y)).trans
    ((congrArg (J.model.fromHom (p+q)) h).trans
      ((J.model.fromHom_product (homCohomology J p x) (homCohomology J q y)).trans
        (((G.alternateExt J.model).map_mul (toFirst G J p x).val (toFirst G J q y).val).trans
          (congrArg₂ (· * ·) (toFirst_val G J x) (toFirst_val G J y))).symm))

/-- A direct representative test for multiplication in Theorem A. -/
theorem toFirst_product (z : (inv J).Z p) (w : (inv J).Z q) (v : (inv J).Z (p+q))
    (F : J.model.cycles) (h : Lifts J z F)
    (e : J.inclusion (p+q) v.val.val = F.val (J.inclusion q w.val.val)) :
    (toFirst G J (p+q) ((inv J).cls _ v)).val =
      (toFirst G J p ((inv J).cls _ z)).val * (toFirst G J q ((inv J).cls _ w)).val := by
  exact (congrArg (fun x => (toFirst G J (p+q) x).val)
    (cup_eq_of_lift J z w v F h e).symm).trans
      (toFirst_cup G J ((inv J).cls p z) ((inv J).cls q w))

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.First.toFirst
#print axioms CharTwo.RatCoh.First.toFirst_unit
#print axioms CharTwo.RatCoh.First.toFirst_cup
#print axioms CharTwo.RatCoh.TermsFixed.cup_lift
#print axioms CharTwo.RatCoh.First.toFirst_product
