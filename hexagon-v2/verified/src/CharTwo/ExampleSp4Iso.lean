import CharTwo.ExampleSp4Orbit
import CharTwo.SymbolPolyGrading
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Graded presentation isomorphism `B' K ≃ₐ[K] H_{Sp₄} ≃ₐ[K] Ext*_{G₁}(k, k)`

Combining Theorem `thm:orbit` (`X_orbitAt`) with the orbit-invariant isomorphism
`orbEquivR : B' K ≃ₐ[K] R_X` from `ExampleSp4Orbit`, we obtain:
1. Over any algebraically closed field `K` of characteristic two:
   - `presentationUntwistH : B' K ≃ₐ[K] Untwist K (group K).H` satisfying
     `orbitRoot (presentationUntwistH K b) = orbMap K b`,
   - bijectivity of `presH K` and `presPolyH K` via the Frobenius ring equivalence
     `frobB' : B' K ≃+* B' K`.
2. By linear descent from `L := AlgebraicClosure K` to an arbitrary characteristic-two
   field `K` (using `P10` coordinates and the field-independent basis `basisEquiv`):
   - `presentationPolyH : B' K ≃ₐ[K] (group K).polyD.H`,
   - `presentationH : B' K ≃ₐ[K] (group K).H`,
   - `presentationExt : B' K ≃ₐ[K] (group K).FirstExt`,
   sending `vB i ↦ v_i` and `pB i j ↦ p_{ij}`, and preserving cohomological degrees
   exactly (`degPiece K q ≃ₗ[K] (group K).Hq q ≃ₗ[K] (group K).FirstExtq q`),
   yielding `finrank (Hq 1) = 4`, `finrank (Hq 2) = 15`,
   `finrank (FirstExtq 1) = 4`, `finrank (FirstExtq 2) = 15` over every char-2 field `K`.
-/
namespace CharTwo.Sp4
noncomputable section
set_option autoImplicit false

open AffineGroup MvPolynomial

/-! ## Part 1: Untwisted and twisted isomorphisms over algebraically closed `K` -/

section AlgClosedIso
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem sq_eq_iff_coord (x y : Coord K) : x ^ 2 = y ^ 2 ↔ x = y := by
  have : IsDomain (Coord K) := (reductive K).domain
  have : CharP (Coord K) 2 := coord_char K
  constructor
  · intro h
    have h0 : (x + y) ^ 2 = 0 := by
      rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
    have hxy : x + y = 0 := eq_zero_of_pow_eq_zero h0
    have h2 : (2 : Coord K) = 0 := CharTwo.two_eq_zero
    linear_combination hxy - y * h2
  · intro h; rw [h]

theorem orbitRoot_presUntwistH (b : B' K) :
    ((group K).coneAction (reductive K).smooth).orbitRoot
        (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
        (reductive K).smooth (presUntwistH K b) =
      orbMap K b := by
  apply (sq_eq_iff_coord K _ _).mp
  rw [AlgebraAction.orbitRoot_sq, pullOrbit_presUntwistH]

theorem presUntwistH_bijective : Function.Bijective (presUntwistH K) := by
  obtain ⟨_, _, horb⟩ := X_orbitAt K
  let sq := horb.lie.squareRoot (reductive K).smooth
  have hcomp : sq.toAlgHom.comp (presUntwistH K) = (orbEquivR K).toAlgHom := by
    apply AlgHom.ext; intro b
    apply Subtype.ext
    exact orbitRoot_presUntwistH K b
  have hbij : Function.Bijective (sq.toAlgHom.comp (presUntwistH K)) := by
    rw [hcomp]; exact (orbEquivR K).bijective
  exact (Function.Bijective.of_comp_iff' sq.bijective (presUntwistH K)).mp hbij

/-- Over algebraically closed `K`, `B' K ≃ₐ[K] Untwist K (group K).H`. -/
def presentationUntwistH : B' K ≃ₐ[K] Untwist K (group K).H :=
  AlgEquiv.ofBijective (presUntwistH K) (presUntwistH_bijective K)

theorem presentationUntwistH_apply (b : B' K) :
    presentationUntwistH K b = presUntwistH K b := rfl

theorem presentationUntwistH_vB (i : Fin 4) :
    presentationUntwistH K (vB K i) = Untwist.of K (group K).H (vH K i) :=
  presUntwistH_vB K i

theorem presentationUntwistH_pB (i j : Fin 4) :
    presentationUntwistH K (pB K i j) = Untwist.of K (group K).H (pH K i j) :=
  presUntwistH_pB K i j

theorem orbitRoot_presentationUntwistH (b : B' K) :
    ((group K).coneAction (reductive K).smooth).orbitRoot
        (coneEval (X_lie K) (X_rsq K)) ((group K).evalHFirst (reductive K).smooth)
        (reductive K).smooth (presentationUntwistH K b) =
      orbMap K b :=
  orbitRoot_presUntwistH K b

/-- The Frobenius field automorphism `c ↦ c ^ 2` on an algebraically closed char-2 field. -/
private def frobField : K ≃+* K :=
  RingEquiv.ofBijective (frobenius K 2)
    ⟨frobenius_inj K 2, fun c => by
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
      exact ⟨a, ha⟩⟩

omit [CharP K 2] [IsAlgClosed K] in
private theorem map_genPoly_presIdeal (σ : K →+* K) :
    ∀ f ∈ presIdeal K, MvPolynomial.map σ f ∈ presIdeal K := by
  have hv (i : Fin 4) : MvPolynomial.map σ (vGen K i) = vGen K i := MvPolynomial.map_X σ _
  have hp (i j : Fin 4) : MvPolynomial.map σ (pGen K i j) = pGen K i j := by
    unfold pGen
    split_ifs
    · exact MvPolynomial.map_X σ _
    · exact MvPolynomial.map_X σ _
    · exact map_zero _
  have hle : presIdeal K ≤ (presIdeal K).comap (MvPolynomial.map σ) := by
    rw [presIdeal, Ideal.span_le]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
    · change MvPolynomial.map σ (linRel K) ∈ presIdeal K
      have heq : MvPolynomial.map σ (linRel K) = linRel K := by
        rw [linRel, map_add, hp, hp]
      rw [heq]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.map σ (cubRel K 0 1 2) ∈ presIdeal K
      have heq : MvPolynomial.map σ (cubRel K 0 1 2) = cubRel K 0 1 2 := by
        rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv, hp, hp, hp]
      rw [heq]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.map σ (cubRel K 0 1 3) ∈ presIdeal K
      have heq : MvPolynomial.map σ (cubRel K 0 1 3) = cubRel K 0 1 3 := by
        rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv, hp, hp, hp]
      rw [heq]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.map σ (cubRel K 0 2 3) ∈ presIdeal K
      have heq : MvPolynomial.map σ (cubRel K 0 2 3) = cubRel K 0 2 3 := by
        rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv, hp, hp, hp]
      rw [heq]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.map σ (cubRel K 1 2 3) ∈ presIdeal K
      have heq : MvPolynomial.map σ (cubRel K 1 2 3) = cubRel K 1 2 3 := by
        rw [cubRel, map_add, map_add, map_mul, map_mul, map_mul, hv, hv, hv, hp, hp, hp]
      rw [heq]; exact Ideal.subset_span (by simp)
    · change MvPolynomial.map σ (quartRel K) ∈ presIdeal K
      have heq : MvPolynomial.map σ (quartRel K) = quartRel K := by
        rw [quartRel, map_add, map_add, map_mul, map_mul, map_mul, hp, hp, hp, hp, hp, hp]
      rw [heq]; exact Ideal.subset_span (by simp)
  intro f hf
  exact hle hf

omit [CharP K 2] [IsAlgClosed K] in
private def mapB'Ring (σ : K →+* K) : B' K →+* B' K :=
  Ideal.Quotient.lift (presIdeal K) ((presMk K).toRingHom.comp (MvPolynomial.map σ))
    (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (map_genPoly_presIdeal K σ f hf))

omit [CharP K 2] [IsAlgClosed K] in
private theorem mapB'Ring_comp (σ τ : K →+* K) (x : B' K) :
    mapB'Ring K σ (mapB'Ring K τ x) = mapB'Ring K (σ.comp τ) x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (presIdeal K) x
  change presMk K (MvPolynomial.map σ (MvPolynomial.map τ f)) =
    presMk K (MvPolynomial.map (σ.comp τ) f)
  rw [MvPolynomial.map_map]

omit [CharP K 2] [IsAlgClosed K] in
private theorem mapB'Ring_id (x : B' K) : mapB'Ring K (RingHom.id K) x = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (presIdeal K) x
  change presMk K (MvPolynomial.map (RingHom.id K) f) = presMk K f
  rw [MvPolynomial.map_id]

/-- Coefficient Frobenius ring equivalence `B' K ≃+* B' K` (`c ↦ c ^ 2`, fixing generators). -/
private def frobB' : B' K ≃+* B' K where
  __ := mapB'Ring K (frobField K).toRingHom
  invFun := mapB'Ring K (frobField K).symm.toRingHom
  left_inv x := by
    change mapB'Ring K (frobField K).symm.toRingHom (mapB'Ring K (frobField K).toRingHom x) = x
    rw [mapB'Ring_comp, show (frobField K).symm.toRingHom.comp (frobField K).toRingHom =
      RingHom.id K from RingHom.ext (frobField K).symm_apply_apply, mapB'Ring_id]
  right_inv x := by
    change mapB'Ring K (frobField K).toRingHom (mapB'Ring K (frobField K).symm.toRingHom x) = x
    rw [mapB'Ring_comp, show (frobField K).toRingHom.comp (frobField K).symm.toRingHom =
      RingHom.id K from RingHom.ext (frobField K).apply_symm_apply, mapB'Ring_id]

private theorem frobB'_vB (i : Fin 4) : frobB' K (vB K i) = vB K i := by
  change presMk K (MvPolynomial.map (frobField K).toRingHom (vGen K i)) = presMk K (vGen K i)
  rw [vGen, MvPolynomial.map_X]

private theorem frobB'_pB (i j : Fin 4) : frobB' K (pB K i j) = pB K i j := by
  change presMk K (MvPolynomial.map (frobField K).toRingHom (pGen K i j)) = presMk K (pGen K i j)
  unfold pGen
  split_ifs
  · rw [MvPolynomial.map_X]
  · rw [MvPolynomial.map_X]
  · rw [map_zero]

private theorem frobB'_algebraMap (c : K) :
    frobB' K (algebraMap K (B' K) c) = algebraMap K (B' K) (c ^ 2) := by
  change presMk K (MvPolynomial.map (frobField K).toRingHom (MvPolynomial.C c)) =
    presMk K (MvPolynomial.C (c ^ 2))
  rw [MvPolynomial.map_C]
  rfl

private theorem untwist_presH_frobB' (x : B' K) :
    Untwist.of K (group K).H (presH K (frobB' K x)) = presUntwistH K x := by
  let lhs : B' K →ₐ[K] Untwist K (group K).H :=
    { toRingHom := ((Untwist.of K (group K).H).toRingHom.comp (presH K).toRingHom).comp
        (frobB' K).toRingHom
      commutes' := fun c => by
        change Untwist.of K (group K).H (presH K (frobB' K (algebraMap K (B' K) c))) =
          algebraMap K (Untwist K (group K).H) c
        rw [frobB'_algebraMap, AlgHom.commutes, Untwist.algebraMap_eq] }
  have heq : lhs = presUntwistH K := B'_hom_ext K
    (fun i => by
      change Untwist.of K (group K).H (presH K (frobB' K (vB K i))) = presUntwistH K (vB K i)
      rw [frobB'_vB, presH_vB, presUntwistH_vB])
    (fun i j _ => by
      change Untwist.of K (group K).H (presH K (frobB' K (pB K i j))) = presUntwistH K (pB K i j)
      rw [frobB'_pB, presH_pB, presUntwistH_pB])
  exact DFunLike.congr_fun heq x

theorem presH_bijective_algClosed : Function.Bijective (presH K) := by
  have hcomp :
      ((Untwist.of K (group K).H).toRingHom.comp (presH K).toRingHom).comp (frobB' K).toRingHom =
        (presUntwistH K).toRingHom :=
    RingHom.ext (untwist_presH_frobB' K)
  have hbij : Function.Bijective
      (((Untwist.of K (group K).H).toRingHom.comp (presH K).toRingHom).comp (frobB' K).toRingHom) := by
    rw [hcomp]; exact presUntwistH_bijective K
  have h1 : Function.Bijective ((Untwist.of K (group K).H).toRingHom.comp (presH K).toRingHom) :=
    (Function.Bijective.of_comp_iff _ (frobB' K).bijective).mp hbij
  exact (Function.Bijective.of_comp_iff' (Untwist.of K (group K).H).bijective (presH K)).mp h1

theorem presPolyH_bijective_algClosed : Function.Bijective (presPolyH K) := by
  have hcomp : (group K).comparison.symm.toAlgHom.comp (presPolyH K) = presH K := rfl
  have hbij : Function.Bijective ((group K).comparison.symm.toAlgHom.comp (presPolyH K)) := by
    rw [hcomp]; exact presH_bijective_algClosed K
  exact (Function.Bijective.of_comp_iff' (group K).comparison.symm.bijective (presPolyH K)).mp hbij

end AlgClosedIso

/-! ## Part 2: Descent from `AlgebraicClosure K` to an arbitrary char-2 field `K` -/

section P10Descent

/-- Differential on `P10 R` transported from `(group R).polyD.d` via `cotangent R`. -/
private def dP10 (R : Type) [Field R] [CharP R 2] : P10 R →ₗ[R] P10 R :=
  (cotangent R).symm.toLinearMap.comp
    ((group R).polyD.d.toLinearMap.comp (cotangent R).toLinearMap)

private theorem cotangent_dP10 (R : Type) [Field R] [CharP R 2] (f : P10 R) :
    cotangent R (dP10 R f) = (group R).polyD.d (cotangent R f) :=
  (cotangent R).apply_symm_apply _

private theorem dP10_C (R : Type) [Field R] [CharP R 2] (c : R) :
    dP10 R (MvPolynomial.C c) = 0 := by
  apply (cotangent R).injective
  rw [cotangent_dP10, map_zero]
  have hC : cotangent R (MvPolynomial.C c) = algebraMap R (group R).Q c :=
    (cotangent R).commutes c
  rw [hC]
  exact (group R).polyD.d.map_algebraMap c

private theorem dP10_mul (R : Type) [Field R] [CharP R 2] (f g : P10 R) :
    dP10 R (f * g) = f * dP10 R g + g * dP10 R f := by
  apply (cotangent R).injective
  rw [cotangent_dP10, map_mul (cotangent R), map_add, map_mul (cotangent R),
    map_mul (cotangent R), cotangent_dP10, cotangent_dP10]
  exact (group R).polyD.product _ _

private theorem dP10_pow (R : Type) [Field R] [CharP R 2] {f : P10 R} (hf : dP10 R f = 0) (n : ℕ) :
    dP10 R (f ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero]; exact dP10_C R 1
  | succ n ih =>
    rw [pow_succ, dP10_mul, ih, hf, mul_zero, mul_zero, add_zero]

private theorem dP10_X (R : Type) [Field R] [CharP R 2] (t : SymIdx) :
    dP10 R (MvPolynomial.X t) =
      ∑ k : Fin 4, MvPolynomial.X (symIdx t.val.1 k) * MvPolynomial.X (symIdx (swap k) t.val.2) := by
  apply (cotangent R).injective
  rw [cotangent_dP10, map_sum]
  simp only [map_mul]
  change (group R).polyD.d (tangentMap R (MvPolynomial.X t)) =
    ∑ k : Fin 4, tangentMap R (MvPolynomial.X (symIdx t.val.1 k)) *
      tangentMap R (MvPolynomial.X (symIdx (swap k) t.val.2))
  rw [tangentMap_X, d_Z]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tangentMap_symIdx, tangentMap_symIdx]

private def vP10 (R : Type) [Field R] [CharP R 2] (i : Fin 4) : P10 R :=
  MvPolynomial.X (symIdx i i)

private def pP10 (R : Type) [Field R] [CharP R 2] (i j : Fin 4) : P10 R :=
  MvPolynomial.X (symIdx i i) * MvPolynomial.X (symIdx j j) + MvPolynomial.X (symIdx i j) ^ 2

private theorem cotangent_vP10 (R : Type) [Field R] [CharP R 2] (i : Fin 4) :
    cotangent R (vP10 R i) = vPoly R i :=
  tangentMap_symIdx R i i

private theorem cotangent_pP10 (R : Type) [Field R] [CharP R 2] (i j : Fin 4) :
    cotangent R (pP10 R i j) = pPoly R i j := by
  change tangentMap R (MvPolynomial.X (symIdx i i) * MvPolynomial.X (symIdx j j) +
    MvPolynomial.X (symIdx i j) ^ 2) = _
  rw [map_add, map_mul, map_pow, tangentMap_symIdx, tangentMap_symIdx, tangentMap_symIdx]
  rfl

private theorem dP10_vP10 (R : Type) [Field R] [CharP R 2] (i : Fin 4) : dP10 R (vP10 R i) = 0 := by
  apply (cotangent R).injective
  rw [cotangent_dP10, cotangent_vP10, d_vPoly, map_zero]

private theorem dP10_pP10 (R : Type) [Field R] [CharP R 2] (i j : Fin 4) :
    dP10 R (pP10 R i j) = 0 := by
  apply (cotangent R).injective
  rw [cotangent_dP10, cotangent_pP10, d_pPoly, map_zero]

/-- Explicit cycle representative in `P10 R` of the `p`-th normal-form basis element `basisElem R p`. -/
private def repElem (R : Type) [Field R] [CharP R 2] (p : BIdx) : P10 R :=
  (vP10 R 0 ^ p.1 0 * pP10 R 0 1 ^ p.1 1 * pP10 R 1 2 ^ p.1 2 * vP10 R 3 ^ p.1 3) *
  (pP10 R 0 3 ^ p.2.val 0 * vP10 R 1 ^ p.2.val 1 * pP10 R 0 2 ^ p.2.val 2 *
   pP10 R 1 3 ^ p.2.val 3 * vP10 R 2 ^ p.2.val 4)

private theorem dP10_repElem (R : Type) [Field R] [CharP R 2] (p : BIdx) :
    dP10 R (repElem R p) = 0 := by
  have hmul {a b : P10 R} (ha : dP10 R a = 0) (hb : dP10 R b = 0) : dP10 R (a * b) = 0 := by
    rw [dP10_mul, ha, hb, mul_zero, mul_zero, add_zero]
  exact hmul
    (hmul (hmul (hmul (dP10_pow R (dP10_vP10 R 0) _) (dP10_pow R (dP10_pP10 R 0 1) _))
      (dP10_pow R (dP10_pP10 R 1 2) _)) (dP10_pow R (dP10_vP10 R 3) _))
    (hmul (hmul (hmul (hmul (dP10_pow R (dP10_pP10 R 0 3) _) (dP10_pow R (dP10_vP10 R 1) _))
      (dP10_pow R (dP10_pP10 R 0 2) _)) (dP10_pow R (dP10_pP10 R 1 3) _))
      (dP10_pow R (dP10_vP10 R 2) _))

private theorem repElem_mem_cycles (R : Type) [Field R] [CharP R 2] (p : BIdx) :
    cotangent R (repElem R p) ∈ (group R).polyD.cycles := by
  rw [Differential.mem_cycles, ← cotangent_dP10, dP10_repElem, map_zero]

private theorem zmod5_single_apply_val (a b : ZMod 5) (n : ℕ) :
    Finsupp.single a n b = if a.val = b.val then n else 0 := by
  rw [Finsupp.single_apply]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (congrArg ZMod.val h)]
  · rw [ite_eq_right h, ite_eq_right (fun hv => h (ZMod.val_injective 5 hv))]

private theorem zmod5_val_1 : (1 : ZMod 5).val = 1 := rfl
private theorem zmod5_val_2 : (2 : ZMod 5).val = 2 := rfl
private theorem zmod5_val_3 : (3 : ZMod 5).val = 3 := rfl
private theorem zmod5_val_4 : (4 : ZMod 5).val = 4 := rfl

private theorem cls_repElem (R : Type) [Field R] [CharP R 2] (p : BIdx) :
    (group R).polyD.cls ⟨cotangent R (repElem R p), repElem_mem_cycles R p⟩ =
      presPolyH R (basisElem R p) := by
  have hfin4 : p.1 = Finsupp.single 0 (p.1 0) + Finsupp.single 1 (p.1 1) +
      Finsupp.single 2 (p.1 2) + Finsupp.single 3 (p.1 3) := by
    ext i; fin_cases i <;> simp
  have hz5 : p.2.val = Finsupp.single (0 : ZMod 5) (p.2.val 0) +
      Finsupp.single (1 : ZMod 5) (p.2.val 1) + Finsupp.single (2 : ZMod 5) (p.2.val 2) +
      Finsupp.single (3 : ZMod 5) (p.2.val 3) + Finsupp.single (4 : ZMod 5) (p.2.val 4) := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      match i with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
      | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp [Finsupp.add_apply, zmod5_single_apply_val,
        zmod5_val_1, zmod5_val_2, zmod5_val_3, zmod5_val_4]
  have hsmon : (monomial p.1 (1 : R) : SPoly R) =
      X 0 ^ p.1 0 * X 1 ^ p.1 1 * X 2 ^ p.1 2 * X 3 ^ p.1 3 := by
    have hX (i : Fin 4) (n : ℕ) : (X i : SPoly R) ^ n = monomial (Finsupp.single i n) 1 :=
      X_pow_eq_monomial
    rw [hX, hX, hX, hX, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
      mul_one, mul_one, mul_one]
    exact congrArg (fun d => monomial d (1 : R)) hfin4
  have hbmon : (monomial p.2.val (1 : SPoly R) : PentPoly R) =
      X (0 : ZMod 5) ^ p.2.val 0 * X (1 : ZMod 5) ^ p.2.val 1 * X (2 : ZMod 5) ^ p.2.val 2 *
      X (3 : ZMod 5) ^ p.2.val 3 * X (4 : ZMod 5) ^ p.2.val 4 := by
    have hX (i : ZMod 5) (n : ℕ) :
        (X i : PentPoly R) ^ n = monomial (Finsupp.single i n) 1 := X_pow_eq_monomial
    rw [hX, hX, hX, hX, hX, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, mul_one, mul_one, mul_one, mul_one]
    exact congrArg (fun m => monomial m (1 : SPoly R)) hz5
  have hbe : basisElem R p =
      (vB R 0 ^ p.1 0 * pB R 0 1 ^ p.1 1 * pB R 1 2 ^ p.1 2 * vB R 3 ^ p.1 3) *
      (pB R 0 3 ^ p.2.val 0 * vB R 1 ^ p.2.val 1 * pB R 0 2 ^ p.2.val 2 *
       pB R 1 3 ^ p.2.val 3 * vB R 2 ^ p.2.val 4) := by
    rw [basisElem_eq, hsmon, bMonPent, hbmon]
    simp only [map_mul, map_pow]
    have hs0 : sPolyToB' R (X 0) = vB R 0 := MvPolynomial.aeval_X _ 0
    have hs1 : sPolyToB' R (X 1) = pB R 0 1 := MvPolynomial.aeval_X _ 1
    have hs2 : sPolyToB' R (X 2) = pB R 1 2 := MvPolynomial.aeval_X _ 2
    have hs3 : sPolyToB' R (X 3) = vB R 3 := MvPolynomial.aeval_X _ 3
    have hb0 : ofPent R (pentMk R (X (0 : ZMod 5))) = pB R 0 3 := MvPolynomial.eval₂Hom_X' _ _ 0
    have hb1 : ofPent R (pentMk R (X (1 : ZMod 5))) = vB R 1 := MvPolynomial.eval₂Hom_X' _ _ 1
    have hb2 : ofPent R (pentMk R (X (2 : ZMod 5))) = pB R 0 2 := MvPolynomial.eval₂Hom_X' _ _ 2
    have hb3 : ofPent R (pentMk R (X (3 : ZMod 5))) = pB R 1 3 := MvPolynomial.eval₂Hom_X' _ _ 3
    have hb4 : ofPent R (pentMk R (X (4 : ZMod 5))) = vB R 2 := MvPolynomial.eval₂Hom_X' _ _ 4
    rw [hs0, hs1, hs2, hs3, hb0, hb1, hb2, hb3, hb4]
  rw [hbe]
  simp only [map_mul, map_pow, presPolyH_vB, presPolyH_pB_all]
  have hcyc :
      (⟨cotangent R (repElem R p), repElem_mem_cycles R p⟩ : (group R).polyD.cycles) =
      (vCycle R 0 ^ p.1 0 * pCycle R 0 1 ^ p.1 1 * pCycle R 1 2 ^ p.1 2 * vCycle R 3 ^ p.1 3) *
      (pCycle R 0 3 ^ p.2.val 0 * vCycle R 1 ^ p.2.val 1 * pCycle R 0 2 ^ p.2.val 2 *
       pCycle R 1 3 ^ p.2.val 3 * vCycle R 2 ^ p.2.val 4) := by
    apply Subtype.ext
    simp only [repElem, map_mul, map_pow, cotangent_vP10, cotangent_pP10,
      Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    rfl
  rw [hcyc]
  simp only [map_mul, map_pow]
  rfl

/-- `R`-linear cycle lifting `B' R →ₗ[R] P10 R` along the normal-form basis. -/
private def liftRep (R : Type) [Field R] [CharP R 2] : B' R →ₗ[R] P10 R :=
  (Finsupp.linearCombination R (repElem R)).comp (basisEquiv R).toLinearMap

private theorem liftRep_basisElem (R : Type) [Field R] [CharP R 2] (p : BIdx) :
    liftRep R (basisElem R p) = repElem R p := by
  change Finsupp.linearCombination R (repElem R) (basisEquiv R (basisElem R p)) = repElem R p
  rw [basisElem, LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single, one_smul]

private theorem dP10_liftRep (R : Type) [Field R] [CharP R 2] (x : B' R) :
    dP10 R (liftRep R x) = 0 := by
  conv_lhs => rw [basis_expansion R x]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, map_smul, liftRep_basisElem, dP10_repElem, smul_zero]

private theorem liftRep_mem_cycles (R : Type) [Field R] [CharP R 2] (x : B' R) :
    cotangent R (liftRep R x) ∈ (group R).polyD.cycles := by
  rw [Differential.mem_cycles, ← cotangent_dP10, dP10_liftRep, map_zero]

private theorem cls_liftRep (R : Type) [Field R] [CharP R 2] (x : B' R) :
    (group R).polyD.cls ⟨cotangent R (liftRep R x), liftRep_mem_cycles R x⟩ =
      presPolyH R x := by
  conv_rhs => rw [basis_expansion R x]
  rw [map_sum]
  have hcyc :
      (⟨cotangent R (liftRep R x), liftRep_mem_cycles R x⟩ : (group R).polyD.cycles) =
      ∑ p ∈ (basisEquiv R x).support,
        (basisEquiv R x p) • ⟨cotangent R (repElem R p), repElem_mem_cycles R p⟩ := by
    apply Subtype.ext
    change cotangent R (liftRep R x) =
      (group R).polyD.cycles.val
        (∑ p ∈ (basisEquiv R x).support,
          (basisEquiv R x p) • ⟨cotangent R (repElem R p), repElem_mem_cycles R p⟩)
    rw [map_sum]
    conv_lhs => rw [basis_expansion R x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, liftRep_basisElem]; rfl
  rw [hcyc, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, cls_repElem]

section ScalarExtension
variable (K L : Type) [Field K] [CharP K 2] [Field L] [CharP L 2] [Algebra K L]

private def mapP10 : P10 K →ₐ[K] P10 L :=
  MvPolynomial.mapAlgHom (Algebra.ofId K L)

omit [CharP K 2] [CharP L 2] in
private theorem mapP10_C (c : K) : mapP10 K L (MvPolynomial.C c) = MvPolynomial.C (algebraMap K L c) :=
  MvPolynomial.map_C (algebraMap K L) c

omit [CharP K 2] [CharP L 2] in
private theorem mapP10_X (t : SymIdx) : mapP10 K L (MvPolynomial.X t) = MvPolynomial.X t :=
  MvPolynomial.map_X (algebraMap K L) t

private theorem mapP10_dP10 (f : P10 K) :
    dP10 L (mapP10 K L f) = mapP10 K L (dP10 K f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [mapP10_C, dP10_C, dP10_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p t hp =>
    rw [map_mul, dP10_mul, dP10_mul, map_add, map_mul, map_mul, hp]
    rw [mapP10_X, dP10_X, dP10_X, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mapP10_X, mapP10_X]

private theorem mapP10_repElem (p : BIdx) :
    mapP10 K L (repElem K p) = repElem L p := by
  have hv (i : Fin 4) : mapP10 K L (vP10 K i) = vP10 L i := mapP10_X K L _
  have hp (i j : Fin 4) : mapP10 K L (pP10 K i j) = pP10 L i j := by
    simp only [pP10, map_add, map_mul, map_pow, mapP10_X]
  simp only [repElem, map_mul, map_pow, hv, hp]

private theorem mapP10_liftRep (x : B' K) :
    mapP10 K L (liftRep K x) = liftRep L (baseChangeB' K L x) := by
  conv_lhs => rw [basis_expansion K x]
  conv_rhs => rw [basis_expansion K x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, AlgHom.map_smul_of_tower, liftRep_basisElem, baseChangeB'_basisElem,
    mapP10_repElem, ← algebraMap_smul L (basisEquiv K x p) (basisElem L p),
    map_smul, liftRep_basisElem, algebraMap_smul]

omit [CharP K 2] [CharP L 2] in
private def retractP10Fun (π : L →ₗ[K] K) (f : P10 L) : P10 K :=
  ∑ d ∈ f.support, monomial d (π (f.coeff d))

omit [CharP K 2] [CharP L 2] in
private theorem coeff_retractP10Fun (π : L →ₗ[K] K) (f : P10 L) (d : SymIdx →₀ ℕ) :
    (retractP10Fun K L π f).coeff d = π (f.coeff d) := by
  classical
  rw [retractP10Fun, coeff_sum]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · simp [coeff_monomial]
    · intro m _ hmd; simp [coeff_monomial, hmd]
    · intro h; exact absurd hd h
  · rw [notMem_support_iff.mp hd, map_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmd : m ≠ d := fun he => hd (he ▸ hm)
    simp [coeff_monomial, hmd]

omit [CharP K 2] [CharP L 2] in
private def retractP10 (π : L →ₗ[K] K) : P10 L →ₗ[K] P10 K where
  toFun := retractP10Fun K L π
  map_add' f g := by
    ext d
    change (retractP10Fun K L π (f + g)).coeff d =
      (retractP10Fun K L π f + retractP10Fun K L π g).coeff d
    rw [coeff_retractP10Fun]
    have h1 : (f + g).coeff d = f.coeff d + g.coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) d
    have h2 : (retractP10Fun K L π f + retractP10Fun K L π g).coeff d =
        (retractP10Fun K L π f).coeff d + (retractP10Fun K L π g).coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) d
    rw [h1, h2, coeff_retractP10Fun, coeff_retractP10Fun, map_add]
  map_smul' c f := by
    ext d
    change (retractP10Fun K L π (c • f)).coeff d = (c • retractP10Fun K L π f).coeff d
    rw [coeff_retractP10Fun]
    have h1 : (c • f).coeff d = c • f.coeff d := by
      rw [← algebraMap_smul L c f]
      exact (DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul (algebraMap K L c) f) d).trans
        (Algebra.smul_def c (f.coeff d)).symm
    have h2 : (c • retractP10Fun K L π f).coeff d = c * (retractP10Fun K L π f).coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul c _) d
    rw [h1, h2, coeff_retractP10Fun, map_smul, smul_eq_mul]

omit [CharP K 2] [CharP L 2] in
private theorem coeff_retractP10 (π : L →ₗ[K] K) (f : P10 L) (d : SymIdx →₀ ℕ) :
    (retractP10 K L π f).coeff d = π (f.coeff d) :=
  coeff_retractP10Fun K L π f d

omit [CharP K 2] [CharP L 2] in
private theorem retractP10_smul_mapP10 (π : L →ₗ[K] K) (c : L) (g : P10 K) :
    retractP10 K L π (c • mapP10 K L g) = π c • g := by
  ext d
  rw [coeff_retractP10]
  have h1 : (c • mapP10 K L g).coeff d = c * (mapP10 K L g).coeff d :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul c (mapP10 K L g)) d
  have h2 : (mapP10 K L g).coeff d = algebraMap K L (g.coeff d) :=
    MvPolynomial.coeff_map (algebraMap K L) g d
  have h3 : (π c • g).coeff d = π c * g.coeff d :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul (π c) g) d
  rw [h1, h2, h3, mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

omit [CharP K 2] [CharP L 2] in
private theorem retractP10_mapP10 (π : L →ₗ[K] K) (hπ : π 1 = 1) (g : P10 K) :
    retractP10 K L π (mapP10 K L g) = g := by
  have h := retractP10_smul_mapP10 K L π 1 g
  rwa [one_smul, hπ, one_smul] at h

private theorem retractP10_dP10 (π : L →ₗ[K] K) (f : P10 L) :
    retractP10 K L π (dP10 L f) = dP10 K (retractP10 K L π f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial d c =>
    have hm1 : (monomial d c : P10 L) = c • mapP10 K L (monomial d (1 : K)) := by
      change monomial d c = c • MvPolynomial.map (algebraMap K L) (monomial d (1 : K))
      rw [MvPolynomial.map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
    rw [hm1, map_smul, mapP10_dP10, retractP10_smul_mapP10, retractP10_smul_mapP10, map_smul]

private theorem retractP10_liftRep (π : L →ₗ[K] K) (y : B' L) :
    retractP10 K L π (liftRep L y) = liftRep K (retractB' K L π y) := by
  conv_lhs => rw [basis_expansion L y]
  conv_rhs => rw [basis_expansion L y]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, liftRep_basisElem, ← mapP10_repElem K L p, retractP10_smul_mapP10,
    retractB'_smul_basisElem, map_smul, liftRep_basisElem]

omit [CharP K 2] [CharP L 2] in
private theorem exists_linear_retraction : ∃ π : L →ₗ[K] K, π 1 = 1 := by
  let f : K →ₗ[K] L := LinearMap.toSpanSingleton K L (1 : L)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h' : algebraMap K L a = algebraMap K L b := by
      simpa only [f, LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one] using hab
    exact (algebraMap K L).injective h'
  let e : K ≃ₗ[K] LinearMap.range f := LinearEquiv.ofInjective f hf_inj
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let π : L →ₗ[K] K := e.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f) W hW)
  refine ⟨π, ?_⟩
  have h1mem : (1 : L) ∈ LinearMap.range f := ⟨1, by simp [f]⟩
  have hproj : Submodule.projectionOnto (LinearMap.range f) W hW (1 : L) = ⟨1, h1mem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨1, h1mem⟩
  change e.symm (Submodule.projectionOnto (LinearMap.range f) W hW 1) = 1
  rw [hproj]
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change (1 : L) = f 1
  simp [f]

end ScalarExtension

end P10Descent

/-! ## Part 3: Main presentation isomorphisms and grading over ANY char-2 field `K` -/

section AnyField
variable (K : Type) [Field K] [CharP K 2]

theorem presPolyH_bijective : Function.Bijective (presPolyH K) := by
  let L := AlgebraicClosure K
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hL := presPolyH_bijective_algClosed L
  constructor
  · intro x y hxy
    have h0 : presPolyH K (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [← cls_liftRep K (x - y), Differential.cls_eq_zero_iff] at h0
    obtain ⟨q, hq⟩ := h0
    have hqP : dP10 K ((cotangent K).symm q) = liftRep K (x - y) := by
      apply (cotangent K).injective
      rw [cotangent_dP10, (cotangent K).apply_symm_apply]
      exact hq
    have hqL : dP10 L (mapP10 K L ((cotangent K).symm q)) =
        liftRep L (baseChangeB' K L (x - y)) := by
      rw [mapP10_dP10, hqP, mapP10_liftRep]
    have hL0 : presPolyH L (baseChangeB' K L (x - y)) = 0 := by
      rw [← cls_liftRep L, Differential.cls_eq_zero_iff]
      refine ⟨cotangent L (mapP10 K L ((cotangent K).symm q)), ?_⟩
      rw [← cotangent_dP10, hqL]
    have hbc0 : baseChangeB' K L (x - y) = 0 := hL.1 (hL0.trans (map_zero (presPolyH L)).symm)
    have hsub0 : x - y = 0 := baseChangeB'_injective K L (hbc0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hsub0
  · intro c
    obtain ⟨z, rfl⟩ := (group K).polyD.cls_surjective c
    let zP : P10 K := (cotangent K).symm z.val
    have hzP : dP10 K zP = 0 := by
      apply (cotangent K).injective
      rw [cotangent_dP10, (cotangent K).apply_symm_apply, z.prop, map_zero]
    let zL : (group L).polyD.cycles :=
      ⟨cotangent L (mapP10 K L zP), by
        rw [Differential.mem_cycles, ← cotangent_dP10, mapP10_dP10, hzP, map_zero, map_zero]⟩
    obtain ⟨y, hy⟩ := hL.2 ((group L).polyD.cls zL)
    rw [← cls_liftRep L y, Differential.cls_eq_iff] at hy
    obtain ⟨w, hw⟩ := hy
    have hwP : dP10 L ((cotangent L).symm w) = liftRep L y - mapP10 K L zP := by
      apply (cotangent L).injective
      rw [cotangent_dP10, (cotangent L).apply_symm_apply, map_sub]
      exact hw
    obtain ⟨π, hπ⟩ := exists_linear_retraction K L
    have hret : dP10 K (retractP10 K L π ((cotangent L).symm w)) =
        liftRep K (retractB' K L π y) - zP := by
      rw [← retractP10_dP10, hwP, map_sub, retractP10_liftRep, retractP10_mapP10 K L π hπ]
    refine ⟨retractB' K L π y, ?_⟩
    rw [← cls_liftRep K, Differential.cls_eq_iff]
    refine ⟨cotangent K (retractP10 K L π ((cotangent L).symm w)), ?_⟩
    rw [← cotangent_dP10, hret, map_sub, (cotangent K).apply_symm_apply]

theorem presH_bijective : Function.Bijective (presH K) :=
  ((group K).comparison.symm.bijective).comp (presPolyH_bijective K)

theorem presExt_bijective : Function.Bijective (presExt K) :=
  ((group K).barExt.bijective).comp (presH_bijective K)

/-- Graded algebra isomorphism `B' K ≃ₐ[K] (group K).polyD.H` over every char-2 field `K`. -/
def presentationPolyH : B' K ≃ₐ[K] (group K).polyD.H :=
  AlgEquiv.ofBijective (presPolyH K) (presPolyH_bijective K)

/-- Graded algebra isomorphism `B' K ≃ₐ[K] (group K).H` over every char-2 field `K`. -/
def presentationH : B' K ≃ₐ[K] (group K).H :=
  AlgEquiv.ofBijective (presH K) (presH_bijective K)

/-- Graded algebra isomorphism `B' K ≃ₐ[K] (group K).FirstExt` over every char-2 field `K`. -/
def presentationExt : B' K ≃ₐ[K] (group K).FirstExt :=
  AlgEquiv.ofBijective (presExt K) (presExt_bijective K)

theorem presentationPolyH_vB (i : Fin 4) : presentationPolyH K (vB K i) = vCls K i :=
  presPolyH_vB K i

theorem presentationPolyH_pB (i j : Fin 4) : presentationPolyH K (pB K i j) = pCls K i j :=
  presPolyH_pB_all K i j

theorem presentationH_vB (i : Fin 4) : presentationH K (vB K i) = vH K i :=
  presH_vB K i

theorem presentationH_pB (i j : Fin 4) : presentationH K (pB K i j) = pH K i j :=
  presH_pB K i j

theorem presentationExt_vB (i : Fin 4) : presentationExt K (vB K i) = vExt K i :=
  presExt_vB K i

theorem presentationExt_pB (i j : Fin 4) : presentationExt K (pB K i j) = pExt K i j :=
  presExt_pB K i j

/-! ## Exact cohomological grading preservation over every char-2 field `K` -/

private theorem basisElem_mem_polyPiece (p : BIdx) :
    presPolyH K (basisElem K p) ∈ Symbol.polyPiece (group K).polyD (idxA p + 2 * idxB p) := by
  rw [← cls_repElem K p]
  refine (group K).polyD.mem_piece.mpr ⟨_, (mem_homogeneousSubmodule _ _).mpr ?_, rfl⟩
  have hv (i : Fin 4) : (cotangent K (vP10 K i)).IsHomogeneous 1 := by
    rw [cotangent_vP10]; exact Z_hom K i i
  have hp (i j : Fin 4) : (cotangent K (pP10 K i j)).IsHomogeneous 2 := by
    rw [cotangent_pP10, pPoly, pow_two]
    exact ((Z_hom K i i).mul (Z_hom K j j)).add ((Z_hom K i j).mul (Z_hom K i j))
  have h1 :
      (cotangent K (vP10 K 0 ^ p.1 0 * pP10 K 0 1 ^ p.1 1 * pP10 K 1 2 ^ p.1 2 *
        vP10 K 3 ^ p.1 3)).IsHomogeneous (sDegA p.1 + 2 * sDegB p.1) := by
    simp only [map_mul, map_pow]
    have hm := ((((hv 0).pow (p.1 0)).mul ((hp 0 1).pow (p.1 1))).mul
      ((hp 1 2).pow (p.1 2))).mul ((hv 3).pow (p.1 3))
    convert hm using 1
    simp only [sDegA, sDegB]; ring
  have h2 :
      (cotangent K (pP10 K 0 3 ^ p.2.val 0 * vP10 K 1 ^ p.2.val 1 * pP10 K 0 2 ^ p.2.val 2 *
        pP10 K 1 3 ^ p.2.val 3 * vP10 K 2 ^ p.2.val 4)).IsHomogeneous
          (bDegA p.2.val + 2 * bDegB p.2.val) := by
    simp only [map_mul, map_pow]
    have hm := (((((hp 0 3).pow (p.2.val 0)).mul ((hv 1).pow (p.2.val 1))).mul
      ((hp 0 2).pow (p.2.val 2))).mul ((hp 1 3).pow (p.2.val 3))).mul ((hv 2).pow (p.2.val 4))
    convert hm using 1
    simp only [bDegA, bDegB]; ring
  change (cotangent K (repElem K p)).IsHomogeneous (idxA p + 2 * idxB p)
  rw [repElem, map_mul]
  convert h1.mul h2 using 1
  simp only [idxA, idxB]; ring

theorem mem_degPiece_iff_basisEquiv (q : ℕ) (x : B' K) :
    x ∈ degPiece K q ↔ ∀ p ∈ (basisEquiv K x).support, idxA p + 2 * idxB p = q := by
  constructor
  · intro hx
    let S : Submodule K (B' K) :=
      { carrier := {y | ∀ p ∈ (basisEquiv K y).support, idxA p + 2 * idxB p = q}
        zero_mem' := fun p hp => by
          rw [map_zero, Finsupp.support_zero] at hp; exact absurd hp (Finset.notMem_empty _)
        add_mem' := fun {y₁ y₂} hy₁ hy₂ p hp => by
          rw [map_add] at hp
          rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
          · exact hy₁ p h1
          · exact hy₂ p h2
        smul_mem' := fun c y hy p hp => by
          rw [map_smul] at hp
          exact hy p (Finsupp.support_smul hp) }
    have hle : degPiece K q ≤ S := by
      rw [degPiece]
      refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
      intro y hy p hp
      have hab' := (mem_bidegPiece_iff_basisEquiv K a b y).mp hy p hp
      rw [hab'.1, hab'.2, hab]
    exact hle hx
  · intro h
    rw [basis_expansion K x]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    have hle : bidegPiece K (idxA p) (idxB p) ≤ degPiece K q :=
      le_iSup_of_le (idxA p) (le_iSup_of_le (idxB p) (le_iSup_of_le (h p hp) le_rfl))
    exact hle (basisElem_mem_bidegPiece K p)

theorem presentationPolyH_mem_piece (q : ℕ) (x : B' K) :
    x ∈ degPiece K q ↔
      presentationPolyH K x ∈ (group K).polyD.piece (homogeneousSubmodule (group K).Index K q) := by
  constructor
  · intro hx
    change presPolyH K x ∈ Symbol.polyPiece (group K).polyD q
    rw [basis_expansion K x, map_sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hd := (mem_degPiece_iff_basisEquiv K q x).mp hx p hp
    rw [← hd]
    exact basisElem_mem_polyPiece K p
  · intro hx
    have hx' : presPolyH K x ∈ Symbol.polyPiece (group K).polyD q := hx
    let hQ := (group K).model.quadratic
    let xq : B' K :=
      ∑ p ∈ (basisEquiv K x).support.filter (fun p => idxA p + 2 * idxB p = q),
        (basisEquiv K x p) • basisElem K p
    let xr : B' K :=
      ∑ p ∈ (basisEquiv K x).support.filter (fun p => idxA p + 2 * idxB p ≠ q),
        (basisEquiv K x p) • basisElem K p
    have hsplit : x = xq + xr := by
      conv_lhs => rw [basis_expansion K x]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hxq_mem : xq ∈ degPiece K q := by
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
      have hd : idxA p + 2 * idxB p = q := (Finset.mem_filter.mp hp).2
      have hle : bidegPiece K (idxA p) (idxB p) ≤ degPiece K q :=
        le_iSup_of_le (idxA p) (le_iSup_of_le (idxB p) (le_iSup_of_le hd le_rfl))
      exact hle (basisElem_mem_bidegPiece K p)
    have hproj_eq : Symbol.polyProj hQ q (presPolyH K x) = presPolyH K x := by
      rw [Symbol.polyProj_piece hQ q hx', ite_eq_left rfl]
    have hproj_xq : Symbol.polyProj hQ q (presPolyH K xq) = presPolyH K xq := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_smul, map_smul]
      have hd : idxA p + 2 * idxB p = q := (Finset.mem_filter.mp hp).2
      rw [Symbol.polyProj_piece hQ q (hd ▸ basisElem_mem_polyPiece K p), ite_eq_left rfl]
    have hproj_xr : Symbol.polyProj hQ q (presPolyH K xr) = 0 := by
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [map_smul, map_smul]
      have hne : idxA p + 2 * idxB p ≠ q := (Finset.mem_filter.mp hp).2
      rw [Symbol.polyProj_piece hQ q (basisElem_mem_polyPiece K p), ite_eq_right (Ne.symm hne),
        smul_zero]
    have heq : presPolyH K x = presPolyH K xq := by
      rw [← hproj_eq, hsplit, map_add, map_add, hproj_xq, hproj_xr, add_zero]
    have hxxq : x = xq := (presPolyH_bijective K).1 heq
    rw [hxxq]
    exact hxq_mem

theorem presentationH_mem_Hq (q : ℕ) (x : B' K) :
    x ∈ degPiece K q ↔ presentationH K x ∈ (group K).Hq q := by
  rw [← (group K).comparison_mem_iff]
  have hcomp : (group K).comparison (presentationH K x) = presentationPolyH K x := by
    change (group K).comparison ((group K).comparison.symm (presPolyH K x)) = presPolyH K x
    exact (group K).comparison.apply_symm_apply _
  rw [hcomp]
  exact presentationPolyH_mem_piece K q x

theorem presentationExt_mem_FirstExtq (q : ℕ) (x : B' K) :
    x ∈ degPiece K q ↔ presentationExt K x ∈ (group K).FirstExtq q := by
  rw [← (group K).barExt_degree]
  change x ∈ degPiece K q ↔ (group K).barExt (presentationH K x) ∈
    ((group K).Hq q).map (group K).barExt.toLinearMap
  rw [Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨presentationH K x, (presentationH_mem_Hq K q x).mp hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    have hy' : y = presentationH K x := (group K).barExt.injective heq
    rw [hy'] at hy
    exact (presentationH_mem_Hq K q x).mpr hy

private def subEquivOfAlgEquiv {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (e : A ≃ₐ[K] B) (U : Submodule K A) (V : Submodule K B)
    (h : ∀ x : A, x ∈ U ↔ e x ∈ V) : U ≃ₗ[K] V where
  toFun x := ⟨e x.val, (h x.val).mp x.prop⟩
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)
  invFun y := ⟨e.symm y.val, (h (e.symm y.val)).mpr (by rw [e.apply_symm_apply]; exact y.prop)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Linear isomorphism `degPiece K q ≃ₗ[K] (group K).Hq q` for every `q : ℕ`. -/
def degPieceEquivHq (q : ℕ) : degPiece K q ≃ₗ[K] (group K).Hq q :=
  subEquivOfAlgEquiv K (presentationH K) (degPiece K q) ((group K).Hq q)
    (presentationH_mem_Hq K q)

/-- Linear isomorphism `degPiece K q ≃ₗ[K] (group K).FirstExtq q` for every `q : ℕ`. -/
def degPieceEquivFirstExtq (q : ℕ) : degPiece K q ≃ₗ[K] (group K).FirstExtq q :=
  subEquivOfAlgEquiv K (presentationExt K) (degPiece K q) ((group K).FirstExtq q)
    (presentationExt_mem_FirstExtq K q)

omit [CharP K 2] in
theorem degPiece_one_eq : degPiece K 1 = bidegPiece K 1 0 := by
  apply le_antisymm
  · rw [degPiece]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    have h1 : a = 1 ∧ b = 0 := by omega
    rw [h1.1, h1.2]
  · exact le_iSup_of_le 1 (le_iSup_of_le 0 (le_iSup_of_le (by omega) le_rfl))

theorem finrank_Hq_1 : Module.finrank K ((group K).Hq 1) = 4 := by
  rw [← (degPieceEquivHq K 1).finrank_eq, degPiece_one_eq, finrank_bidegPiece_10]

theorem finrank_FirstExtq_1 : Module.finrank K ((group K).FirstExtq 1) = 4 := by
  rw [← (degPieceEquivFirstExtq K 1).finrank_eq, degPiece_one_eq, finrank_bidegPiece_10]

theorem finrank_Hq_2 : Module.finrank K ((group K).Hq 2) = 15 := by
  rw [← (degPieceEquivHq K 2).finrank_eq, finrank_degPiece_2]

theorem finrank_FirstExtq_2 : Module.finrank K ((group K).FirstExtq 2) = 15 := by
  rw [← (degPieceEquivFirstExtq K 2).finrank_eq, finrank_degPiece_2]

end AnyField

end
end CharTwo.Sp4
