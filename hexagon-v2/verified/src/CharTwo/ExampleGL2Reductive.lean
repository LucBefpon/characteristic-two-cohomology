import CharTwo.ExampleGL2Coordinates
import CharTwo.SymbolSLReductive
import CharTwo.SmoothDomain

/-!
# Smoothness, geometric connectedness, trivial unipotent radical, and reductivity of GL₂
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open Polynomial
variable {K R S L : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem lift_matrix (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (x : Mat S) :
    ∃ y : Mat R, Matrix.GeneralLinearGroup.map p.toRingHom y = x := by
  obtain ⟨a, ha⟩ := hp (x.val 0 0)
  obtain ⟨b, hb⟩ := hp (x.val 0 1)
  obtain ⟨c, hc⟩ := hp (x.val 1 0)
  obtain ⟨e, he⟩ := hp (x.val 1 1)
  obtain ⟨t, ht⟩ := hp (detInvVal x)
  let z := t * (a * e - b * c) - 1
  have hz' : p z = 0 := by
    change p (t * (a * e - b * c) - 1) = 0
    rw [map_sub, map_mul, map_sub, map_mul, map_mul, map_one, ha, hb, hc, he, ht, det_eq,
      detInvVal_mul_det, sub_self]
  have hdet : ((1 - z) * t) * (a * e - b * c) = 1 := by
    calc
      ((1 - z) * t) * (a * e - b * c) = 1 - z * z := by unfold z; ring
      _ = 1 := by rw [hz z z hz' hz', sub_zero]
  refine ⟨mkMat a b c e ((1 - z) * t) hdet, Units.ext (Matrix.ext fun i j => ?_)⟩
  change p ((mkMat a b c e ((1 - z) * t) hdet).val i j) = x.val i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact he

theorem smooth (K : Type) [Field K] : (functor K).Smooth :=
  fun p hp hz x => lift_matrix p hp hz x

def diagOne {T : Type} [CommRing T] (d : Tˣ) : Mat T :=
  mkMat d.val 0 0 1 d⁻¹.val (by simp)

theorem diagOne_one {T : Type} [CommRing T] : diagOne (1 : Tˣ) = 1 :=
  Units.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [diagOne, mkMat_val])

theorem diagOne_mul_SL {T : Type} [Field T] (x : Mat T) :
    ∃ y : SL2.Mat T, diagOne (Matrix.GeneralLinearGroup.det x) *
      Matrix.SpecialLinearGroup.toGL y = x := by
  let d := Matrix.GeneralLinearGroup.det x
  let d' : T := (d⁻¹ : Tˣ)
  have hd : (d' * x.val 0 0) * x.val 1 1 - (d' * x.val 0 1) * x.val 1 0 = 1 := by
    calc
      _ = d' * (x.val 0 0 * x.val 1 1 - x.val 0 1 * x.val 1 0) := by ring
      _ = d' * x.val.det := by rw [det_eq]
      _ = 1 := d.inv_val
  refine ⟨SL2.matrix (d' * x.val 0 0) (d' * x.val 0 1) (x.val 1 0) (x.val 1 1) hd,
    Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [mul_apply]
  have hmul : x.val.det * x.val.det⁻¹ = 1 :=
    mul_inv_cancel₀ (Matrix.GeneralLinearGroup.det x).ne_zero
  fin_cases i <;> fin_cases j <;>
    simp [diagOne, mkMat_val, SL2.matrix, d', d, ← mul_assoc, hmul]

section Connected
variable (K) [Field L] [Algebra K L]

private def unitPowerHom (t : Lˣ) : Multiplicative ℤ →* L where
  toFun n := ((t ^ Multiplicative.toAdd n : Lˣ) : L)
  map_one' := by simp
  map_mul' a b := by
    change ((t ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) : Lˣ) : L) = _
    rw [zpow_add, Units.val_mul]

private def atLaurent (t : Lˣ) : AddMonoidAlgebra L ℤ →ₐ[K] L :=
  (AddMonoidAlgebra.lift L L ℤ (unitPowerHom t)).restrictScalars K

private theorem atLaurent_single (t : Lˣ) (n : ℤ) (c : L) :
    atLaurent K t (AddMonoidAlgebra.single n c) = c * ((t ^ n : Lˣ) : L) := by
  change AddMonoidAlgebra.lift L L ℤ (unitPowerHom t) (AddMonoidAlgebra.single n c) = _
  rw [AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

private theorem laurent_regular {f : (functor K).obj L → L} (hf : (functor K).Regular f)
    (p : (functor K).obj (AddMonoidAlgebra L ℤ)) :
    ∃ q : AddMonoidAlgebra L ℤ, ∀ t : Lˣ, f ((functor K).map (atLaurent K t) p) = atLaurent K t q := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, c i • (z i).app (AddMonoidAlgebra L ℤ) p, fun t => ?_⟩
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsmul : atLaurent K t (c i • (z i).app (AddMonoidAlgebra L ℤ) p) =
      c i * atLaurent K t ((z i).app (AddMonoidAlgebra L ℤ) p) := by
    change AddMonoidAlgebra.lift L L ℤ (unitPowerHom t) _ = _
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsmul, (z i).natural]

private theorem poly_regular {f : (functor K).obj L → L} (hf : (functor K).Regular f)
    (p : (functor K).obj L[X]) :
    ∃ q : L[X], ∀ t : L, f ((functor K).map (SL2.atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * (z i).app L[X] p, fun t => ?_⟩
  rw [h, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_C, (z i).natural, SL2.atScalar_apply]

private theorem laurent_to_poly (q : AddMonoidAlgebra L ℤ) :
    ∃ (m : ℤ) (p : L[X]), (q = 0 ↔ p = 0) ∧
      ∀ t : Lˣ, atLaurent K t q = ((t ^ m : Lˣ) : L) * p.eval t.val := by
  classical
  by_cases hq : q = 0
  · refine ⟨0, 0, by simp [hq], fun t => by simp [hq]⟩
  have hq' : q.coeff ≠ 0 := fun h => hq (AddMonoidAlgebra.ext h)
  have hne : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq'
  let m : ℤ := q.coeff.support.min' hne
  let p : L[X] := ∑ n ∈ q.coeff.support, C (q.coeff n) * X ^ (n - m).toNat
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hc : (Polynomial.lcoeff L 0) p = 0 := by rw [hp0, map_zero]
    rw [map_sum] at hc
    have hsum : ∑ n ∈ q.coeff.support, (Polynomial.lcoeff L 0) (C (q.coeff n) * X ^ (n - m).toNat) =
        q.coeff m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro n hn hnm
        have hle : m ≤ n := Finset.min'_le _ _ hn
        change (C (q.coeff n) * X ^ (n - m).toNat).coeff 0 = 0
        rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hm
        exact absurd (Finset.min'_mem _ hne) hm
    rw [hsum] at hc
    exact (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)) hc
  refine ⟨m, p, ⟨fun h => absurd h hq, fun h => absurd h hp_ne⟩, fun t => ?_⟩
  have hrep : q = ∑ n ∈ q.coeff.support, AddMonoidAlgebra.single n (q.coeff n) := by
    apply AddMonoidAlgebra.ext
    ext k
    rw [show (∑ n ∈ q.coeff.support, AddMonoidAlgebra.single n (q.coeff n)).coeff k =
        ∑ n ∈ q.coeff.support, (AddMonoidAlgebra.single n (q.coeff n)).coeff k from by
      induction q.coeff.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]]
    have hsingle (n : ℤ) : (AddMonoidAlgebra.single n (q.coeff n)).coeff k =
        Finsupp.single n (q.coeff n) k := rfl
    simp_rw [hsingle]
    by_cases hk : k ∈ q.coeff.support
    · rw [Finset.sum_eq_single k]
      · exact (Finsupp.single_eq_same).symm
      · intro n _ hnk; exact Finsupp.single_eq_of_ne hnk.symm
      · intro h; exact absurd hk h
    · rw [Finsupp.notMem_support_iff.mp hk, Finset.sum_eq_zero]
      intro n hn
      exact Finsupp.single_eq_of_ne (fun h => hk (h.symm ▸ hn))
  conv_lhs => rw [hrep]
  rw [map_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [atLaurent_single, eval_mul, eval_C, eval_pow, eval_X]
  have hle : m ≤ n := Finset.min'_le _ _ hn
  have hexp : m + ((n - m).toNat : ℤ) = n := by omega
  calc
    q.coeff n * ((t ^ n : Lˣ) : L)
        = q.coeff n * ((t ^ (m + ((n - m).toNat : ℤ)) : Lˣ) : L) := by rw [hexp]
    _ = q.coeff n * (((t ^ m : Lˣ) : L) * ((t ^ ((n - m).toNat : ℤ) : Lˣ) : L)) := by
      rw [zpow_add, Units.val_mul]
    _ = ((t ^ m : Lˣ) : L) * (q.coeff n * t.val ^ (n - m).toNat) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]; ring

private def universalDiag : Mat (AddMonoidAlgebra L ℤ) :=
  let u : (AddMonoidAlgebra L ℤ)ˣ :=
    ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : L), AddMonoidAlgebra.single (-1 : ℤ) (1 : L),
      by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl,
      by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl⟩
  diagOne u

private theorem map_universalDiag (t : Lˣ) :
    (functor K).map (atLaurent K t) (universalDiag (L := L)) = diagOne t := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change atLaurent K t ((universalDiag (L := L)).val i j) = (diagOne t).val i j
  fin_cases i <;> fin_cases j
  · change atLaurent K t (AddMonoidAlgebra.single (1 : ℤ) (1 : L)) = t.val
    rw [atLaurent_single, one_mul, zpow_one]
  · exact map_zero _
  · exact map_zero _
  · exact map_one _

theorem connected [Infinite L] :
    (functor K).Connected (Set.univ : Set ((functor K).obj L)) := by
  let F := functor K
  have side (U V : Set (F.obj L)) (hU : F.Closed U) (hV : F.Closed V)
      (cover : Set.univ ⊆ U ∪ V) (disj : Set.univ ∩ U ∩ V = ∅)
      (ho : (1 : F.obj L) ∉ V) : Set.univ ⊆ U := by
    have hdiag (d : Lˣ) : diagOne d ∈ U := by
      by_contra hn
      obtain ⟨f, hf, hfd, hfu⟩ := hU (diagOne d) hn
      obtain ⟨g, hg, hgo, hgv⟩ := hV 1 ho
      obtain ⟨r, hr⟩ := laurent_regular K hf (universalDiag (L := L))
      obtain ⟨s, hs⟩ := laurent_regular K hg (universalDiag (L := L))
      obtain ⟨mr, pr, hpr, her⟩ := laurent_to_poly K r
      obtain ⟨ms, ps, hps, hes⟩ := laurent_to_poly K s
      have hzero : X * pr * ps = 0 := by
        apply Polynomial.funext
        intro x
        rw [eval_mul, eval_mul, eval_X, eval_zero]
        by_cases hx : x = 0
        · simp [hx]
        · let t : Lˣ := Units.mk0 x hx
          have hmul : atLaurent K t r * atLaurent K t s = 0 := by
            rw [← hr t, ← hs t]
            rcases cover (Set.mem_univ (F.map (atLaurent K t) universalDiag)) with h | h
            · rw [hfu _ h, zero_mul]
            · rw [hgv _ h, mul_zero]
          rw [her t, hes t] at hmul
          have hu1 : ((t ^ mr : Lˣ) : L) ≠ 0 := Units.ne_zero _
          have hu2 : ((t ^ ms : Lˣ) : L) ≠ 0 := Units.ne_zero _
          have hprod : pr.eval x * ps.eval x = 0 := by
            have : (((t ^ mr : Lˣ) : L) * ((t ^ ms : Lˣ) : L)) * (pr.eval x * ps.eval x) = 0 := by
              calc _ = ((t ^ mr : Lˣ) : L) * pr.eval t.val * (((t ^ ms : Lˣ) : L) * ps.eval t.val) := by
                    change _ = ((t ^ mr : Lˣ) : L) * pr.eval x * (((t ^ ms : Lˣ) : L) * ps.eval x); ring
                _ = 0 := hmul
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hu1 hu2)
          rw [mul_assoc, hprod, mul_zero]
      rcases mul_eq_zero.mp hzero with h1 | hps0
      · have hpr0 : pr = 0 := (mul_eq_zero.mp h1).resolve_left X_ne_zero
        exact hfd (by rw [← map_universalDiag K d, hr d, hpr.mpr hpr0, map_zero])
      · exact hgo (by
          change g (1 : Mat L) = 0
          rw [← diagOne_one (T := L), ← map_universalDiag K 1, hs 1, hps.mpr hps0, map_zero])
    intro x _
    by_contra hn
    obtain ⟨y, hy⟩ := diagOne_mul_SL x
    let d := Matrix.GeneralLinearGroup.det x
    have hdv : diagOne d ∉ V := fun hv => by
      have he : diagOne d ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _, hdiag d⟩, hv⟩
      exact Set.notMem_empty _ (disj ▸ he)
    obtain ⟨f, hf, hfx, hfu⟩ := hU x hn
    obtain ⟨g, hg, hgd, hgv⟩ := hV (diagOne d) hdv
    obtain ⟨p, hp0, hp1⟩ := SL2.path K (L := L) y
    let q : Mat L[X] := Matrix.GeneralLinearGroup.map Polynomial.C (diagOne d) *
      Matrix.SpecialLinearGroup.toGL p
    have hq_eval (t : L) : F.map (SL2.atScalar K t) q =
        diagOne d * Matrix.SpecialLinearGroup.toGL ((SL2.matrices K).map (SL2.atScalar K t) p) := by
      change Matrix.GeneralLinearGroup.map (SL2.atScalar K t).toRingHom _ = _
      rw [map_mul]
      congr 1
      · apply Units.ext
        apply Matrix.ext
        intro i j
        change SL2.atScalar K t (C ((diagOne d).val i j)) = (diagOne d).val i j
        rw [SL2.atScalar_apply, eval_C]
      · apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
    have hq0 : F.map (SL2.atScalar K (0 : L)) q = diagOne d := by
      rw [hq_eval, hp0]
      change diagOne d * Matrix.SpecialLinearGroup.toGL (1 : SL2.Mat L) = diagOne d
      rw [map_one, mul_one]
    have hq1 : F.map (SL2.atScalar K (1 : L)) q = x := by
      rw [hq_eval, hp1, hy]
    obtain ⟨r, hr⟩ := poly_regular K hf q
    obtain ⟨s, hs⟩ := poly_regular K hg q
    have hz : r * s = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul, eval_zero, ← hr, ← hs]
      rcases cover (Set.mem_univ (F.map (SL2.atScalar K t) q)) with h | h
      · rw [hfu _ h, zero_mul]
      · rw [hgv _ h, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hfx (by rw [← hq1, hr, h, eval_zero])
    · exact hgd (by rw [← hq0, hs, h, eval_zero])
  refine ⟨⟨1, Set.mem_univ _⟩, fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : F.obj L) ∈ V
  · right
    have disj' : Set.univ ∩ V ∩ U = ∅ := by
      rw [Set.inter_right_comm]
      exact disj
    apply side V U hV hU (by rw [Set.union_comm]; exact cover) disj'
    intro h'
    have he : (1 : F.obj L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  · exact Or.inl (side U V hU hV cover disj h)

end Connected

section Radical
variable [Field L] [CharP L 2]

private theorem pow_two_eq_one_iff (x : L) (n : ℕ) : x ^ (2 ^ n : ℕ) = 1 → x = 1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    intro h
    rw [pow_succ', pow_mul] at h
    have h2 : x ^ 2 = 1 := ih (x ^ 2) h
    have h0 : (x + 1) ^ 2 = 0 := by
      rw [CharTwo.add_sq, h2, one_pow, CharTwo.add_self_eq_zero]
    have hx1 : x + 1 = 0 := eq_zero_of_pow_eq_zero h0
    calc
      x = x + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (x + 1) + 1 := (add_assoc _ _ _).symm
      _ = 1 := by rw [hx1, zero_add]

theorem trivial_radical (U : Subgroup (Mat L)) (hn : U.Normal)
    (hu : ∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) : U = ⊥ := by
  have hdet (u : Mat L) (hmem : u ∈ U) : u.val.det = 1 := by
    obtain ⟨n, hpow⟩ := hu u hmem
    have hd : (Matrix.GeneralLinearGroup.det u) ^ (2 ^ n : ℕ) = 1 := by
      rw [← map_pow, hpow, map_one]
    have hd' : u.val.det ^ (2 ^ n : ℕ) = 1 := by
      have := congrArg Units.val hd
      simpa [Units.val_pow_eq_pow_val] using this
    exact pow_two_eq_one_iff u.val.det n hd'
  let V : Subgroup (SL2.Mat L) := U.comap Matrix.SpecialLinearGroup.toGL
  have hV_norm : V.Normal := by
    constructor
    intro v hv g
    change Matrix.SpecialLinearGroup.toGL (g * v * g⁻¹) ∈ U
    rw [map_mul, map_mul, map_inv]
    exact hn.conj_mem _ hv _
  have hV_unip : ∀ v ∈ V, ∃ n : ℕ, v ^ (2 ^ n : ℕ) = 1 := by
    intro v hv
    obtain ⟨n, hpow⟩ := hu (Matrix.SpecialLinearGroup.toGL v) hv
    refine ⟨n, Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_⟩
    have hval := congrArg (fun M : Mat L => M.val i j) hpow
    rw [← map_pow] at hval
    exact hval
  have hV_bot : V = ⊥ := SL2.trivial_radical V hV_norm hV_unip
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u huU
  let v : SL2.Mat L := ⟨u.val, hdet u huU⟩
  have hvV : v ∈ V := by
    change Matrix.SpecialLinearGroup.toGL v ∈ U
    have heq : Matrix.SpecialLinearGroup.toGL v = u := Units.ext rfl
    rwa [heq]
  rw [hV_bot, Subgroup.mem_bot] at hvV
  have heq : Matrix.SpecialLinearGroup.toGL v = u := Units.ext rfl
  rw [← heq, hvV, map_one]

end Radical

variable (K)

theorem noncommutative : ∃ x y : (group K).Point K, x * y ≠ y * x := by
  let f := (points K K).symm
  let u := Matrix.SpecialLinearGroup.toGL (SL2.upper (1 : K))
  let l := Matrix.SpecialLinearGroup.toGL (SL2.lower (1 : K))
  refine ⟨f u, f l, fun he => SL2.noncommuting (R := K) ?_⟩
  have hgl : u * l = l * u := f.injective (by rw [map_mul, map_mul, he])
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrArg (fun M : Mat K => M.val i j) hgl

variable [CharP K 2]

theorem functor_reductive : (functor K).Reductive where
  smooth := smooth K
  connected L _ _ _ := connected K (L := L)
  radical := by
    intro L _ _ _ U hn _ _ hu
    let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    exact trivial_radical (L := L) U hn hu

theorem reductive : (group K).Reductive :=
  (coordinates K).reductive_iff.mp (functor_reductive K)

theorem domain : IsDomain (Coord K) := (reductive K).domain

end
end CharTwo.GL2
