import CharTwo.BarYonedaClasses
import CharTwo.BarYonedaEndpoints

/-!
# Yoneda multiplication is the normalized cup product

For two positive degrees we join the sequences at the common trivial
module. A degree-zero endomorphism acts by pushout on the left and by
pullback on the right. When both degrees are zero we use composition.
The comparison is proved for these operations on representatives,
then descends through the zigzag equivalence relation.
-/
namespace CharTwo.Bar.Yoneda.Extension
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K} {p q : ℕ}

def reindex (h : p = q) (x : Extension ε p) : Extension ε q := h ▸ x

def product : {p q : ℕ} → Extension ε p → Extension ε q → Extension ε (p+q)
  | _,_,.zero a,.zero b => .zero (a.comp b)
  | _,_,.zero a,.positive d =>
      reindex (Nat.zero_add _).symm (.positive (d.pushout a))
  | _,_,.positive e,.zero b => .positive (e.pullback b)
  | _,_,.positive e,.positive d => reindex (by omega) (.positive (e.splice d))

variable [Module.Finite K A] {x x' : Extension ε p} {y y' : Extension ε q} {z w : Cycle ε}

theorem Checks.reindex (h : x.Checks z) (hp : p = q) : (x.reindex hp).Checks z := by
  subst q
  exact h

theorem right_zero {a : End ε} (h : (zero a).Checks w) (z : Cycle ε) :
    (into ε z).comp a = into ε (z*w) := by
  change (unitMap ε).comp a = into ε w at h
  rw [← lift_into,← h,← LinearMap.comp_assoc,lift_unitMap]

variable [CharP K 2]

theorem Checks.post {e : Self ε q} (h : (positive e).Checks w)
    (hz : z.val ∈ piece K (V ε) p) :
    e.Rep ε p (into ε z) (into ε (z*w)) := by
  change e.Rep ε 0 (unitMap ε) (into ε w) at h
  have he := h.post (liftCycles ε z) (lift_degree ε hz)
  change e.Rep ε p ((lift ε z.val).comp (unitMap ε)) ((lift ε z.val).comp (into ε w)) at he
  rwa [lift_into,lift_unitMap] at he

theorem Checks.product (h : x.Checks z) (k : y.Checks w) : (x.product y).Checks (z*w) := by
  cases x with
  | zero a =>
    cases y with
    | zero b =>
      change (unitMap ε).comp a = into ε z at h
      change (unitMap ε).comp (a.comp b) = into ε (z*w)
      rw [← LinearMap.comp_assoc,h,right_zero k]
    | positive d =>
      rw [Extension.product]
      apply Checks.reindex
      have hz := h.degree
      change (unitMap ε).comp a = into ε z at h
      have he := k.post hz
      rw [← h] at he
      obtain ⟨v,hv⟩ := (d.pushout a).represents (unit_identifies ε).toCocycle
      have hd := hv.pre (d.pushout_maps a)
      exact hv.adjust (hd.compare he)
  | @positive m e =>
    cases y with
    | zero b =>
      change e.Rep ε 0 (unitMap ε) (into ε z) at h
      have ht := h.pre (e.pullback_maps b)
      rw [right_zero k] at ht
      exact ht
    | positive d =>
      rw [Extension.product]
      apply Checks.reindex
      have hz := h.degree
      change e.Rep ε 0 (unitMap ε) (into ε z) at h
      exact h.splice (by rw [Nat.zero_add]; exact k.post hz)

theorem value_product (x : Extension ε p) (y : Extension ε q) :
    (x.product y).value = x.value * y.value := by
  obtain ⟨z,hz⟩ := x.checks_some
  obtain ⟨w,hw⟩ := y.checks_some
  rw [(hz.product hw).value_eq,hz.value_eq,hw.value_eq,map_mul]

theorem Same.product (h : x.Same x') (k : y.Same y') :
    (x.product y).Same (x'.product y') := by
  rw [same_iff_value,value_product,value_product,same_iff_value.mp h,same_iff_value.mp k]

def multiply : Classes ε p → Classes ε q → Classes ε (p+q) :=
  Quotient.lift₂ (fun x y => (x.product y).project)
    (fun _ _ _ _ h k => project_eq.mpr (Same.product h k))

theorem multiply_project (x : Extension ε p) (y : Extension ε q) :
    multiply x.project y.project = (x.product y).project := rfl

theorem equiv_multiply (x : Classes ε p) (y : Classes ε q) :
    (equiv ε (p+q) (multiply x y)).val = (equiv ε p x).val * (equiv ε q y).val := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact value_product x y

theorem value_splice (e : Self ε p) (d : Self ε q) :
    (positive (e.splice d)).value = (positive e).value * (positive d).value := by
  obtain ⟨z,hz⟩ := (positive e).checks_some
  obtain ⟨w,hw⟩ := (positive d).checks_some
  have hc := hz.degree
  change e.Rep ε 0 (unitMap ε) (into ε z) at hz
  have he : (positive (e.splice d)).Checks (z*w) :=
    hz.splice (by rw [Nat.zero_add]; exact hw.post hc)
  change (positive e).Checks z at hz
  rw [he.value_eq,hz.value_eq,hw.value_eq,map_mul]

end
end CharTwo.Bar.Yoneda.Extension
