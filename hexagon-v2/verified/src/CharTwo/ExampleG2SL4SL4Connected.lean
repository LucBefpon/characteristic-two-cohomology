import CharTwo.ExampleG2SL4SL4Coordinates
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Smoothness and geometric connectedness of `SL₄`

- Infinitesimal smoothness: lift the 16 entries across a square-zero kernel and rescale row `0`
  by `1 - (det A - 1)`.
- Geometric connectedness: every element of `SL₄(L)` over a field `L` factors as a product of
  elementary transvections (`Matrix.Pivot` + rank-two diagonal blocks `diagPair`), joined to `1`
  by polynomial paths over `L[X]`.
-/
namespace CharTwo.G2SL4.SL4
noncomputable section
set_option autoImplicit false
open Polynomial

section Smooth
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem lift_matrix (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (x : Mat S) :
    ∃ y : Mat R, Matrix.SpecialLinearGroup.map p.toRingHom y = x := by
  choose M hM using fun i j : Fin 4 => hp (x i j)
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.of M
  have hAp : p.toRingHom.mapMatrix A = x.val := by
    ext i j
    exact hM i j
  let z : R := A.det - 1
  have hz' : p z = 0 := by
    change p (A.det - 1) = 0
    rw [map_sub, map_one, sub_eq_zero]
    exact (RingHom.map_det p.toRingHom A).trans (by rw [hAp, determinant])
  let A' : Matrix (Fin 4) (Fin 4) R := A.updateRow 0 ((1 - z) • A 0)
  have hdet : A'.det = 1 := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hA : A.det = 1 + z := by simp [z]
    rw [hA]
    calc
      (1 - z) * (1 + z) = 1 - z * z := by ring
      _ = 1 := by rw [hz z z hz' hz', sub_zero]
  refine ⟨.mk A' hdet, Matrix.SpecialLinearGroup.ext _ _ ?_⟩
  intro i j
  change p (A' i j) = x i j
  by_cases hi : i = 0
  · subst hi
    change p ((1 - z) * M 0 j) = x 0 j
    rw [map_mul, map_sub, map_one, hz', sub_zero, one_mul, hM]
  · change p (A.updateRow 0 ((1 - z) • A 0) i j) = x i j
    rw [Matrix.updateRow_ne hi]
    exact hM i j

theorem smooth (K : Type) [Field K] : (matrices K).Smooth :=
  fun p hp hz x => lift_matrix p hp hz x

end Smooth

section Connected
variable {K L : Type} [Field K] [Field L]

theorem map_transvection {R S : Type} [CommRing R] [CommRing S]
    (p : R →+* S) {i j : Fin 4} (h : i ≠ j) (z : R) :
    Matrix.SpecialLinearGroup.map p (Matrix.SpecialLinearGroup.transvection h z) =
      Matrix.SpecialLinearGroup.transvection h (p z) := by
  apply Matrix.SpecialLinearGroup.ext
  intro u v
  change p (((1 : Matrix (Fin 4) (Fin 4) R) + Matrix.single i j z) u v) = _
  simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.single_apply, Matrix.one_apply]
  split <;> simp

theorem single_mul_single {R : Type} [CommRing R] {i j k l : Fin 4} (a b : R) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else (0 : Matrix (Fin 4) (Fin 4) R) := by
  ext u v
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply]
      split_ifs <;> simp_all
    · intro r _ hrj
      simp [hrj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hjk
    all_goals simp

private def weylElem {i j : Fin 4} (h : i ≠ j) (c : L) : Mat L :=
  transvec h c * transvec h.symm (-c⁻¹) * transvec h c

private theorem weylElem_val {i j : Fin 4} (h : i ≠ j) {c : L} (hc : c ≠ 0) :
    (weylElem h c).val =
      (1 : Matrix (Fin 4) (Fin 4) L) - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j c + Matrix.single j i (-c⁻¹) := by
  have ht (u v : Fin 4) (huv : u ≠ v) (z : L) :
      (transvec huv z).val = (1 : Matrix (Fin 4) (Fin 4) L) + Matrix.single u v z := rfl
  simp only [weylElem, Matrix.SpecialLinearGroup.coe_mul, ht, add_mul, mul_add, one_mul, mul_one,
    single_mul_single, ite_true, h.symm, ite_false, add_zero]
  have h1 : c * -c⁻¹ = -1 := by field_simp [hc]
  have h2 : -c⁻¹ * c = -1 := by field_simp [hc]
  have h3 : -1 * c = -c := by ring
  rw [h1, h2, h3]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> ring

private def diagPair (i j : Fin 4) (h : i ≠ j) (u : L) : Mat L :=
  weylElem h u * weylElem h (-1)

private theorem diagPair_apply {i j : Fin 4} (h : i ≠ j) {u : L} (hu : u ≠ 0) (a b : Fin 4) :
    diagPair i j h u a b =
      if a = b then (if a = i then u else if a = j then u⁻¹ else 1) else 0 := by
  have hval : (diagPair i j h u).val = (weylElem h u).val * (weylElem h (-1)).val := rfl
  change (diagPair i j h u).val a b = _
  rw [hval, weylElem_val h hu, weylElem_val h (neg_ne_zero.mpr one_ne_zero)]
  have hinv : -(-1 : L)⁻¹ = 1 := by simp
  rw [hinv]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    single_mul_single, ite_true, h, h.symm, ite_false, add_zero, sub_zero]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi; simp [h.symm]
    · by_cases hbj : b = j
      · subst hbj; simp [h, h.symm]
      · simp [Ne.symm hbi, Ne.symm hbj]
  · by_cases haj : a = j
    · subst haj
      by_cases hbj : b = a
      · subst hbj; simp [h, h.symm]
      · by_cases hbi : b = i
        · subst hbi; simp [h, h.symm]
        · simp [Ne.symm hbi, Ne.symm hbj]
    · by_cases hab : a = b
      · subst hab; simp [hai, haj, Ne.symm hai, Ne.symm haj]
      · simp [hab, Ne.symm hai, Ne.symm haj]

private def genMonoid : Submonoid (Mat L) :=
  Submonoid.closure {g | ∃ (i j : Fin 4) (h : i ≠ j) (c : L), g = transvec h c}

private theorem transvec_mem_gen {i j : Fin 4} (h : i ≠ j) (c : L) :
    transvec h c ∈ genMonoid (L := L) :=
  Submonoid.subset_closure ⟨i, j, h, c, rfl⟩

private theorem diagPair_mem_gen {i j : Fin 4} (h : i ≠ j) (u : L) :
    diagPair i j h u ∈ genMonoid (L := L) := by
  unfold diagPair weylElem
  refine mul_mem ?_ ?_ <;> exact mul_mem (mul_mem (transvec_mem_gen _ _) (transvec_mem_gen _ _))
    (transvec_mem_gen _ _)

private theorem list_prod_mem_gen (l : List (Matrix.TransvectionStruct (Fin 4) L)) :
    ∃ g : Mat L, g ∈ genMonoid (L := L) ∧
      g.val = (l.map Matrix.TransvectionStruct.toMatrix).prod := by
  induction l with
  | nil => exact ⟨1, one_mem _, rfl⟩
  | cons t ts ih =>
    obtain ⟨g, hg, hgv⟩ := ih
    refine ⟨transvec t.hij t.c * g, mul_mem (transvec_mem_gen t.hij t.c) hg, ?_⟩
    simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, hgv]
    rfl

private theorem diagPair_val {i j : Fin 4} (h : i ≠ j) {u : L} (hu : u ≠ 0) :
    (diagPair i j h u).val =
      Matrix.diagonal (fun a : Fin 4 => if a = i then u else if a = j then u⁻¹ else 1) := by
  ext a b
  rw [Matrix.diagonal_apply]
  exact diagPair_apply h hu a b

theorem mem_genMonoid (x : Mat L) : x ∈ genMonoid (L := L) := by
  obtain ⟨l₁, l₂, D, hD⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec x.val
  obtain ⟨g₁, hg₁, hv₁⟩ := list_prod_mem_gen l₁
  obtain ⟨g₂, hg₂, hv₂⟩ := list_prod_mem_gen l₂
  have hdet : D 0 * D 1 * D 2 * D 3 = 1 := by
    have h1 := congrArg Matrix.det hD
    rw [x.prop, Matrix.det_mul, Matrix.det_mul, ← hv₁, ← hv₂, g₁.prop, g₂.prop,
      one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_four] at h1
    exact h1.symm
  have hd0 : D 0 ≠ 0 := fun h => by
    rw [h, zero_mul, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
  have hd1 : D 1 ≠ 0 := fun h => by
    rw [h, mul_zero, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
  have hd2 : D 2 ≠ 0 := fun h => by
    rw [h, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
  have hd01 : D 0 * D 1 ≠ 0 := mul_ne_zero hd0 hd1
  have hd012 : D 0 * D 1 * D 2 ≠ 0 := mul_ne_zero hd01 hd2
  have hd3 : D 3 = (D 0 * D 1 * D 2)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  let dg : Mat L :=
    diagPair 0 1 (by decide) (D 0) * diagPair 1 2 (by decide) (D 0 * D 1) *
      diagPair 2 3 (by decide) (D 0 * D 1 * D 2)
  have hdg : dg.val = Matrix.diagonal D := by
    change (diagPair 0 1 (by decide) (D 0)).val * (diagPair 1 2 (by decide) (D 0 * D 1)).val *
      (diagPair 2 3 (by decide) (D 0 * D 1 * D 2)).val = Matrix.diagonal D
    rw [diagPair_val _ hd0, diagPair_val _ hd01, diagPair_val _ hd012,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · simp
    · simp [hd0]
    · simp; field_simp [hd0, hd1]
    · simp [hd3]
  have hx : x = g₁ * dg * g₂ := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have he := congrFun (congrFun hD i) j
    rw [← hv₁, ← hv₂, ← hdg] at he
    exact he
  rw [hx]
  exact mul_mem (mul_mem hg₁ (mul_mem (mul_mem (diagPair_mem_gen _ _) (diagPair_mem_gen _ _))
    (diagPair_mem_gen _ _))) hg₂

theorem transvection_induction {p : Mat L → Prop}
    (htransvec : ∀ (i j : Fin 4) (hij : i ≠ j) (c : L), p (transvec hij c))
    (hmul : ∀ x y, p x → p y → p (x * y)) (x : Mat L) : p x := by
  refine Submonoid.closure_induction ?_ ?_ ?_ (mem_genMonoid x)
  · rintro _ ⟨i, j, hij, c, rfl⟩
    exact htransvec i j hij c
  · have h1 : (1 : Mat L) = transvec (show (0 : Fin 4) ≠ 1 by decide) 0 := by
      ext i j; simp [transvec_apply, Matrix.one_apply]
    rw [h1]
    exact htransvec 0 1 (by decide) 0
  · exact fun _ _ _ _ => hmul _ _

variable (K) [Algebra K L]

def atScalar (t : L) : L[X] →ₐ[K] L := (aeval t : L[X] →ₐ[L] L).restrictScalars K

theorem atScalar_apply (t : L) (p : L[X]) : atScalar K t p = eval t p :=
  congrFun (coe_aeval_eq_eval t) p

theorem path (x : Mat L) :
    ∃ p : Mat L[X], (matrices K).map (atScalar K (0 : L)) p = 1 ∧
      (matrices K).map (atScalar K (1 : L)) p = x := by
  induction x using transvection_induction with
  | htransvec i j hij c =>
    refine ⟨Matrix.SpecialLinearGroup.transvection hij (X * C c), ?_, ?_⟩
    · change Matrix.SpecialLinearGroup.map (atScalar K (0 : L)).toRingHom _ = (1 : Mat L)
      rw [map_transvection, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, atScalar_apply,
        eval_mul, eval_X, zero_mul, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    · change Matrix.SpecialLinearGroup.map (atScalar K (1 : L)).toRingHom _ = _
      rw [map_transvection, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, atScalar_apply,
        eval_mul, eval_X, one_mul, eval_C]
      rfl
  | hmul x y hx hy =>
    obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨q, hq, hy⟩ := hy
    refine ⟨p * q, ?_, ?_⟩
    · exact (map_mul ((matrices K).map (atScalar K (0 : L))) p q).trans
        ((congrArg₂ (· * ·) hp hq).trans (one_mul _))
    exact (map_mul ((matrices K).map (atScalar K (1 : L))) p q).trans (congrArg₂ (· * ·) hx hy)

theorem path_regular {f : (matrices K).obj L → L} (hf : (matrices K).Regular f)
    (p : (matrices K).obj L[X]) :
    ∃ q : L[X], ∀ t : L, f ((matrices K).map (atScalar K t) p) = q.eval t := by
  obtain ⟨n, z, c, h⟩ := hf
  refine ⟨∑ i, C (c i) * (z i).app L[X] p, fun t => ?_⟩
  rw [h, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_C, (z i).natural, atScalar_apply]

theorem connected [Infinite L] :
    (matrices K).Connected (Set.univ : Set ((matrices K).obj L)) := by
  let F := matrices K
  have side (U V : Set (F.obj L)) (hU : F.Closed U) (hV : F.Closed V)
      (cover : Set.univ ⊆ U ∪ V) (ho : (1 : F.obj L) ∉ V) : Set.univ ⊆ U := by
    intro x _
    by_contra hn
    obtain ⟨f, hf, hfx, hfu⟩ := hU x hn
    obtain ⟨g, hg, hgo, hgv⟩ := hV 1 ho
    obtain ⟨p, hp, hx⟩ := path K (L := L) x
    obtain ⟨r, hr⟩ := path_regular K hf p
    obtain ⟨s, hs⟩ := path_regular K hg p
    have hz : r * s = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul, eval_zero, ← hr, ← hs]
      rcases cover (Set.mem_univ ((matrices K).map (atScalar K t) p)) with h | h
      · rw [hfu _ h, zero_mul]
      rw [hgv _ h, mul_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact hfx (by rw [← hx, hr, h, eval_zero])
    exact hgo (by rw [← hp, hs, h, eval_zero])
  refine ⟨⟨1, Set.mem_univ _⟩, fun U V hU hV cover disj => ?_⟩
  by_cases h : (1 : F.obj L) ∈ V
  · right
    apply side V U hV hU (by rw [Set.union_comm]; exact cover)
    intro h'
    have he : (1 : F.obj L) ∈ Set.univ ∩ U ∩ V := ⟨⟨Set.mem_univ _, h'⟩, h⟩
    exact Set.notMem_empty _ (disj ▸ he)
  exact Or.inl (side U V hU hV cover h)

end Connected
end
end CharTwo.G2SL4.SL4
