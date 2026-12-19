import CharTwo.ExampleSL3Cotangent

/-!
# The Lie algebra, differential, and restricted square of SL₃

Using `generic * generic⁻¹ = 1` in `Coord K`, write `generic = 1 + M` and
`generic⁻¹ = 1 + M'` with entries in the augmentation ideal `m`. In
characteristic two, `M + M' = M * M'`, so `(M + M') - M² = M * (M + M')` has
entries in `m³`. Passing to initial forms gives `d(Z_{ij}) = (Z²)_{ij}` and
identifies the restricted square on `Lie(SL₃) ≃ sl₃(K)` with the matrix square.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
open scoped TensorProduct
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] coord_char

def δ (i j : Fin 3) : Coord K :=
  entry K i j - (1 : Matrix (Fin 3) (Fin 3) (Coord K)) i j

omit [CharP K 2] in
theorem δ_mem (i j : Fin 3) : δ K i j ∈ (group K).m := by
  rw [δ, AffineGroup.mem_m, map_sub, counit]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [CharP K 2] in
theorem σ_δ_mem (i j : Fin 3) : (group K).σ (δ K i j) ∈ (group K).m := by
  rw [AffineGroup.mem_m, AffineGroup.counit_inv]
  exact ((group K).mem_m _).mp (δ_mem K i j)

omit [CharP K 2] in
theorem entry_eq_one_add_δ (i j : Fin 3) :
    entry K i j = (1 : Matrix (Fin 3) (Fin 3) (Coord K)) i j + δ K i j := by
  rw [δ, add_sub_cancel]

omit [CharP K 2] in
theorem σ_entry_eq_one_add_σ_δ (i j : Fin 3) :
    (group K).σ (entry K i j) =
      (1 : Matrix (Fin 3) (Fin 3) (Coord K)) i j + (group K).σ (δ K i j) := by
  have h := congrArg (group K).σ (entry_eq_one_add_δ K i j)
  rw [map_add] at h
  refine h.trans ?_
  congr 1
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem δ_transfer_eq (i j : Fin 3) :
    δ K i j + (group K).σ (δ K i j) =
      ∑ k : Fin 3, δ K i k * (group K).σ (δ K k j) := by
  let M : Matrix (Fin 3) (Fin 3) (Coord K) := Matrix.of (δ K)
  let M' : Matrix (Fin 3) (Fin 3) (Coord K) := Matrix.of fun a b => (group K).σ (δ K a b)
  have h1 : (generic K).val = 1 + M := by
    ext a b; exact entry_eq_one_add_δ K a b
  have h2 : (generic K)⁻¹.val = 1 + M' := by
    ext a b
    exact (inverse K a b).symm.trans (σ_entry_eq_one_add_σ_δ K a b)
  have hmul : (1 + M) * (1 + M') = (1 : Matrix (Fin 3) (Fin 3) (Coord K)) := by
    rw [← h1, ← h2]
    exact congrArg Subtype.val (mul_inv_cancel (generic K))
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, add_assoc] at hmul
  have hz : M + M' + M * M' = 0 := by
    have h0 := congrArg (fun X => X - 1) hmul
    simp only [add_sub_cancel_left, sub_self] at h0
    rw [← add_assoc, add_comm M' M] at h0
    exact h0
  have heq := congrFun (congrFun hz i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at heq
  have hsub : (M + M') i j - (M * M') i j = 0 := by
    rw [CharTwo.sub_eq_add]
    exact heq
  exact sub_eq_zero.mp hsub

theorem δ_transfer_mem_sq (i j : Fin 3) :
    δ K i j + (group K).σ (δ K i j) ∈ (group K).m ^ 2 := by
  rw [δ_transfer_eq]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [pow_two]
  exact Ideal.mul_mem_mul (δ_mem K i k) (σ_δ_mem K k j)

theorem δ_transfer_mod_cube (i j : Fin 3) :
    (δ K i j + (group K).σ (δ K i j)) - ∑ k : Fin 3, δ K i k * δ K k j ∈ (group K).m ^ 3 := by
  have hcalc :
      (δ K i j + (group K).σ (δ K i j)) - ∑ k : Fin 3, δ K i k * δ K k j =
        ∑ k : Fin 3, δ K i k * (δ K k j + (group K).σ (δ K k j)) := by
    rw [δ_transfer_eq, CharTwo.sub_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, add_comm]
  rw [hcalc]
  refine Ideal.sum_mem _ fun k _ => ?_
  have h1 : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
  exact mul_pow_mem h1 (δ_transfer_mem_sq K k j)

abbrev init {n : ℕ} (x : Coord K) (hx : x ∈ (group K).m ^ n) :=
  (group K).initial (reductive K).smooth x hx

theorem δ_initial (i j : Fin 3) (h : δ K i j ∈ (group K).m ^ 1) :
    init K (δ K i j) h = Z K i j := by
  rw [init, jet_initial, δ, map_sub]
  by_cases hij : i = j
  · subst hij; simp [AffineGroup.linearJet_one]
  · simp [hij]

theorem d_Z (i j : Fin 3) :
    (group K).polyD.d (Z K i j) = ∑ k : Fin 3, Z K i k * Z K k j := by
  have h1 : δ K i j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i j
  have hsq : ∑ k : Fin 3, δ K i k * δ K k j ∈ (group K).m ^ 2 := by
    refine Ideal.sum_mem _ fun k _ => ?_
    have ha : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
    have hb : δ K k j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K k j
    exact mul_pow_mem ha hb
  rw [← δ_initial K i j h1, (group K).inversion_d (reductive K).smooth h1]
  have hmod :
      init K (δ K i j + (group K).σ (δ K i j)) ((group K).inversion_raises h1) =
        init K (∑ k : Fin 3, δ K i k * δ K k j) hsq :=
    congrArg ((group K).adicIso (reductive K).smooth)
      ((term_eq_iff (adic (group K).m) _ hsq).mpr (δ_transfer_mod_cube K i j))
  refine hmod.trans ?_
  have hsum : ∀ (S : Finset (Fin 3)) (hS : ∑ k ∈ S, δ K i k * δ K k j ∈ (group K).m ^ 2),
      init K (∑ k ∈ S, δ K i k * δ K k j) hS = ∑ k ∈ S, Z K i k * Z K k j := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      intro hS
      change (group K).initial (reductive K).smooth 0 hS = 0
      exact (group K).initial_zero_iff (reductive K).smooth hS |>.mpr (zero_mem _)
    | insert a s ha ih =>
      intro hS
      have hterm : δ K i a * δ K a j ∈ (group K).m ^ 2 := by
        have h1a : δ K i a ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i a
        have h1b : δ K a j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K a j
        exact mul_pow_mem h1a h1b
      have hrest : ∑ k ∈ s, δ K i k * δ K k j ∈ (group K).m ^ 2 := by
        refine Ideal.sum_mem _ fun k _ => ?_
        have h1a : δ K i k ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i k
        have h1b : δ K k j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K k j
        exact mul_pow_mem h1a h1b
      have heq : ∑ k ∈ insert a s, δ K i k * δ K k j =
          δ K i a * δ K a j + ∑ k ∈ s, δ K i k * δ K k j := Finset.sum_insert ha
      have hadd :
          init K (∑ k ∈ insert a s, δ K i k * δ K k j) hS =
            init K (δ K i a * δ K a j) hterm + init K (∑ k ∈ s, δ K i k * δ K k j) hrest := by
        have hcong : init K (∑ k ∈ insert a s, δ K i k * δ K k j) hS =
            init K (δ K i a * δ K a j + ∑ k ∈ s, δ K i k * δ K k j) (add_mem hterm hrest) :=
          congrArg ((group K).adicIso (reductive K).smooth) (term_congr _ heq)
        exact hcong.trans ((congrArg ((group K).adicIso (reductive K).smooth)
          (term_add (adic (group K).m) hterm hrest).symm).trans (map_add _ _ _))
      rw [hadd, Finset.sum_insert ha, ih hrest]
      congr 1
      have h1a : δ K i a ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K i a
      have h1b : δ K a j ∈ (group K).m ^ 1 := by rw [pow_one]; exact δ_mem K a j
      exact ((group K).initial_mul (reductive K).smooth h1a h1b).trans
        (congrArg₂ (· * ·) (δ_initial K i a h1a) (δ_initial K a j h1b))
  exact hsum Finset.univ hsq

theorem equations :
    (group K).polyD.equations =
      Ideal.span (Set.range fun p : Fin 3 × Fin 3 => ∑ k : Fin 3, Z K p.1 k * Z K k p.2) := by
  apply le_antisymm
  · let I := Ideal.span (Set.range fun p : Fin 3 × Fin 3 => ∑ k : Fin 3, Z K p.1 k * Z K k p.2)
    apply Ideal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := (cotangent K).surjective x
    change (group K).polyD.d (tangentMap K p) ∈ I
    induction p using MvPolynomial.induction_on with
    | C a => rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap]; exact I.zero_mem
    | add p q hp hq => rw [map_add, map_add]; exact I.add_mem hp hq
    | mul_X p t hp =>
      have ht : (group K).polyD.d (tangentMap K (X t)) ∈ I := by
        rw [tangentMap_X, d_Z]
        exact Ideal.subset_span ⟨t.val, rfl⟩
      rw [map_mul, Differential.product]
      exact I.add_mem (I.mul_mem_left _ ht) (I.mul_mem_left _ hp)
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact Ideal.subset_span ⟨Z K p.1 p.2, d_Z K p.1 p.2⟩

/-- The Lie algebra `sl₃(K)` of traceless `3 × 3` matrices over `K`. -/
def sl3 : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) K K)

omit [CharP K 2] in
theorem mem_sl3 (M : Matrix (Fin 3) (Fin 3) K) : M ∈ sl3 K ↔ M.trace = 0 := Iff.rfl

theorem at_jet (x : (group K).lie) (f : Coord K) :
    (group K).model.atVector x ((group K).linearJet f) = x.val.lin f :=
  (group K).model.atVector_linear _ _

def lieMap : (group K).lie →ₗ[K] sl3 K where
  toFun x := ⟨Matrix.of fun i j => x.val.lin (entry K i j), by
    rw [mem_sl3, Matrix.trace, Fin.sum_univ_three]
    change x.val.lin (entry K 0 0) + x.val.lin (entry K 1 1) + x.val.lin (entry K 2 2) = 0
    rw [← at_jet, ← at_jet, ← at_jet, ← map_add, ← map_add, trace_jet, map_zero]⟩
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)
  map_smul' _ _ := Subtype.ext (Matrix.ext fun _ _ => rfl)

theorem lieMap_tangent (x : (group K).lie) :
    (lieMap K x).val = (tangent K K ((group K).model.atVector x)).val := by
  ext i j
  exact (at_jet K x (entry K i j)).symm

theorem lieMap_injective : Function.Injective (lieMap K) := by
  intro x y h
  have ht : tangent K K ((group K).model.atVector x) =
      tangent K K ((group K).model.atVector y) :=
    Subtype.ext ((lieMap_tangent K x).symm.trans ((congrArg Subtype.val h).trans (lieMap_tangent K y)))
  have he := (tangent K K).injective ht
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [← at_jet, ← at_jet, he]

theorem lieMap_surjective : Function.Surjective (lieMap K) := by
  intro M
  let p := atMatrix K M.val M.prop
  let x : (group K).lie := ⟨Dual.ofLin (group K) ((group K).vector p),
    (group K).vector_derives p⟩
  refine ⟨x, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  exact atMatrix_entry K M.val M.prop i j

def lieEquiv : (group K).lie ≃ₗ[K] sl3 K :=
  LinearEquiv.ofBijective (lieMap K) ⟨lieMap_injective K, lieMap_surjective K⟩

theorem lieEquiv_apply (x : (group K).lie) (i j : Fin 3) :
    (lieEquiv K x).val i j = x.val.lin (entry K i j) := rfl

theorem lie_dimension : Module.finrank K (group K).lie = 8 := by
  rw [(lieEquiv K).finrank_eq]
  let e : sl3 K ≃ₗ[K] (LieIdx → K) :=
    { toFun := fun M t => M.val t.val.1 t.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨Matrix.of fun i j =>
          if h : (i, j) = (2, 2) then y ⟨(0, 0), by decide⟩ + y ⟨(1, 1), by decide⟩
          else y ⟨(i, j), h⟩, by
        rw [mem_sl3, Matrix.trace, Fin.sum_univ_three]
        simp only [Matrix.diag_apply, Matrix.of_apply, dite_true,
          show ((0 : Fin 3), (0 : Fin 3)) ≠ (2, 2) by decide,
          show ((1 : Fin 3), (1 : Fin 3)) ≠ (2, 2) by decide, dite_false]
        exact CharTwo.add_self_eq_zero _⟩
      left_inv := fun M => by
        apply Subtype.ext
        ext i j
        by_cases hij : (i, j) = (2, 2)
        · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
          simp only [Matrix.of_apply, dite_true]
          have htr : M.val 0 0 + M.val 1 1 + M.val 2 2 = 0 :=
            (Fin.sum_univ_three _).symm.trans M.prop
          exact (sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; rwa [add_comm] at htr)).symm
        · change (if h : (i, j) = (2, 2) then _ else M.val i j) = M.val i j
          rw [dite_eq_right hij]
      right_inv := fun y => by
        funext t
        change (if h : (t.val.1, t.val.2) = (2, 2) then _ else y ⟨(t.val.1, t.val.2), h⟩) = y t
        rw [dite_eq_right t.prop] }
  rw [e.finrank_eq, Module.finrank_pi]
  decide

theorem lie_rsq (x : (group K).lie) :
    (lieEquiv K ((group K).rsq x)).val = (lieEquiv K x).val * (lieEquiv K x).val := by
  ext i j
  have hv := ((group K).polynomial_d ((group K).jetCovector (entry K i j)) x).symm
  change (lieEquiv K ((group K).rsq x)).val i j =
    (group K).model.atVector x ((group K).polyD.d (Z K i j)) at hv
  rw [hv, d_Z, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, at_jet, at_jet]
  rfl

omit [CharP K 2] in
theorem conjugate_pull_entry (g : (group K).Point K) (i j : Fin 3) :
    (conjugate g).pull (entry K i j) =
      ∑ r : Fin 3, ∑ s : Fin 3,
        (points K K g⁻¹ i r * points K K g s j) • entry K r s := by
  change ((base (Coord K) g)⁻¹ * (group K).generic * base (Coord K) g).eval (entry K i j) = _
  rw [← base_inv, ← points_entry, map_mul, map_mul]
  have hb (h : (group K).Point K) (a b : Fin 3) :
      points K (Coord K) (base (Coord K) h) a b = algebraMap K (Coord K) (points K K h a b) := by
    change (Algebra.ofId K (Coord K)) (h.eval (entry K a b)) = _
    rfl
  have hg : points K (Coord K) (group K).generic = generic K := by
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    rfl
  rw [hg]
  change (((points K (Coord K) (base (Coord K) g⁻¹)).val * (generic K).val) *
    (points K (Coord K) (base (Coord K) g)).val) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hb, hb, generic_entry, Algebra.smul_def (R := K) (A := Coord K), map_mul]
  ring

theorem lie_conj (g : (group K).Point K) (x : (group K).lie) :
    (lieEquiv K ((conjugate g).tangent x)).val =
      (points K K g⁻¹).val * (lieEquiv K x).val * (points K K g).val := by
  ext i j
  change x.val.lin ((conjugate g).pull (entry K i j)) = _
  rw [conjugate_pull_entry, map_sum]
  change ∑ r : Fin 3, x.val.lin (∑ s : Fin 3, _) =
    ∑ s : Fin 3, (∑ r : Fin 3, points K K g⁻¹ i r * (lieEquiv K x).val r s) * points K K g s j
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [lieEquiv_apply]
  ring

theorem lie_conj_inv (g : (group K).Point K) (x : (group K).lie) :
    (lieEquiv K ((conjugate g⁻¹).tangent x)).val =
      (points K K g).val * (lieEquiv K x).val * (points K K g⁻¹).val := by
  rw [lie_conj, inv_inv]

theorem adj_entry {R : Type} [CommRing R] [Algebra K R]
    (g : (group K).Point R) (p : (group K).Q →ₐ[K] R) (i j : Fin 3) :
    (group K).adj g ((group K).vector p) (entry K i j) =
      ((points K R g⁻¹).val * (tangent K R p).val * (points K R g).val) i j := by
  have hconv (u w : Coord K →ₗ[K] R) (a b : Fin 3) :
      (group K).conv u w (entry K a b) = ∑ k : Fin 3, u (entry K a k) * w (entry K k b) := by
    have hΔ : (group K).Δ (entry K a b) = ∑ k : Fin 3, entry K a k ⊗ₜ[K] entry K k b := by
      have hp : Point.extend (AlgHom.id K _) ((group K).generic : (group K).Point _) = _ := rfl
      let q₁ : (group K).Point (Coord K ⊗[K] Coord K) := ⟨Algebra.TensorProduct.includeLeft⟩
      let q₂ : (group K).Point (Coord K ⊗[K] Coord K) := ⟨Algebra.TensorProduct.includeRight⟩
      have hm : (q₁ * q₂).eval (entry K a b) = (group K).Δ (entry K a b) := by
        rw [Point.mul_eval]
        generalize (group K).Δ (entry K a b) = t
        induction t using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, hx, hy]
        | tmul x y =>
          rw [Algebra.TensorProduct.productMap_apply_tmul]
          change (x ⊗ₜ[K] (1 : Coord K)) * ((1 : Coord K) ⊗ₜ[K] y) = x ⊗ₜ[K] y
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [← hm, ← points_entry, map_mul]
      change ((points K _ q₁).val * (points K _ q₂).val) a b = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (entry K a k ⊗ₜ[K] (1 : Coord K)) * ((1 : Coord K) ⊗ₜ[K] entry K k b) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [AffineGroup.conv_apply, hΔ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pair_tmul]
  rw [AffineGroup.adj, hconv]
  simp only [hconv, AlgHom.toLinearMap_apply, ← points_entry, tangent_entries]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply]

end
end CharTwo.SL3
