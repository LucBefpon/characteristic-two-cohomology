import CharTwo.BarYonedaBaer
import CharTwo.BarYonedaProduct

/-!
# Baer addition, scalars and the unit under the comparison

All operations on sequence representatives descend to their ordinary
zigzag classes and agree with the corresponding cohomology operations.
-/
namespace CharTwo.Bar.Yoneda.Extension
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K} {n : ℕ}

def sum : {n : ℕ} → Extension ε n → Extension ε n → Extension ε n
  | _,.zero a,.zero b => .zero (a+b)
  | _,.positive e,.positive d => .positive (e.baer d)

def scalar (ε : A →ₐ[K] K) (c : K) : End ε where
  toFun x := c • x
  map_add' x y := smul_add _ _ _
  map_smul' a x := by
    change c * (ε a * val ε x) = ε a * (c * val ε x)
    rw [mul_left_comm]

variable [Module.Finite K A] {x x' y y' : Extension ε n} {z w : Cycle ε}

omit [Module.Finite K A] in
theorem into_add (z w : Cycle ε) : into ε (z+w) = into ε z + into ε w :=
  map_add (homEquiv ε) z.val w.val

theorem scalar_checks (c : K) : (zero (scalar ε c)).Checks (algebraMap K (Cycle ε) c) := by
  change (unitMap ε).comp (scalar ε c) =
    homEquiv ε (algebraMap K (C ε) c)
  rw [Algebra.algebraMap_eq_smul_one,map_smul]
  exact LinearMap.ext fun x => LinearMap.map_smul_of_tower (unitMap ε) c x

variable [CharP K 2]

theorem Checks.sum (h : x.Checks z) (k : y.Checks w) : (x.sum y).Checks (z+w) := by
  cases x with
  | zero a =>
    cases y with
    | zero b =>
      change (unitMap ε).comp a = into ε z at h
      change (unitMap ε).comp b = into ε w at k
      change (unitMap ε).comp (a+b) = into ε (z+w)
      rw [into_add,← h,← k]
      exact LinearMap.ext fun x => map_add (unitMap ε) (a x) (b x)
  | positive e =>
    cases y with
    | positive d =>
      change e.Rep ε 0 (unitMap ε) (into ε z) at h
      change d.Rep ε 0 (unitMap ε) (into ε w) at k
      have he := (h.pre (e.common_fst d)).add (k.pre (e.common_snd d))
      let X := unitObj ε
      have hu : (unitMap ε).comp (X.fst X) + (unitMap ε).comp (X.snd X) =
          (unitMap ε).comp X.fold := LinearMap.ext fun x => (map_add (unitMap ε) (X.fst X x) (X.snd X x)).symm
      change (e.common d).Rep ε 0
        ((unitMap ε).comp (X.fst X) + (unitMap ε).comp (X.snd X))
        (into ε z + into ε w) at he
      rw [hu,← into_add] at he
      obtain ⟨v,hv⟩ := (e.baer d).represents (unit_identifies ε).toCocycle
      exact hv.adjust ((hv.pre (e.common_fold d)).compare he)

theorem value_sum (x y : Extension ε n) : (x.sum y).value = x.value + y.value := by
  obtain ⟨z,hz⟩ := x.checks_some
  obtain ⟨w,hw⟩ := y.checks_some
  rw [(hz.sum hw).value_eq,hz.value_eq,hw.value_eq,map_add]

theorem Same.sum (h : x.Same x') (k : y.Same y') : (x.sum y).Same (x'.sum y') := by
  rw [same_iff_value,value_sum,value_sum,same_iff_value.mp h,same_iff_value.mp k]

def plus : Classes ε n → Classes ε n → Classes ε n :=
  Quotient.lift₂ (fun x y => (x.sum y).project)
    (fun _ _ _ _ h k => project_eq.mpr (Same.sum h k))

theorem plus_project (x y : Extension ε n) :
    plus x.project y.project = (x.sum y).project := rfl

theorem equiv_plus (x y : Classes ε n) :
    (equiv ε n (plus x y)).val = (equiv ε n x).val + (equiv ε n y).val := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact value_sum x y

theorem value_scalar (ε : A →ₐ[K] K) (c : K) :
    (zero (scalar ε c)).value = algebraMap K (augmented ε) c :=
  (scalar_checks c).value_eq.trans ((cls K (V ε)).commutes c)

theorem value_identity (ε : A →ₐ[K] K) :
    (zero (ε := ε) LinearMap.id).value = 1 := by
  have e : scalar ε 1 = LinearMap.id := LinearMap.ext fun _ => one_smul K _
  rw [← e,value_scalar,map_one]

theorem value_scalar_pushout (e : Self ε n) (c : K) :
    (positive (e.pushout (scalar ε c))).value = c • (positive e).value := by
  have h := value_product (zero (scalar ε c)) (positive e)
  rw [value_scalar,← Algebra.smul_def,product] at h
  have he {q : ℕ} (x : Extension ε n.succ) (k : n.succ = q) :
      (x.reindex k).value = x.value := by subst q; rfl
  rwa [he] at h

end
end CharTwo.Bar.Yoneda.Extension
