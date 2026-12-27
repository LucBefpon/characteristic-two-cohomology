import CharTwo.ExampleSL3Roots
import CharTwo.VertexOrbitInvariantRing

/-!
# Remark `rem:slthree`: non-self-dual torus weights in `R_X`

Take `X = E_{31} ∈ sl₃` (index `(2, 0)` in `Fin 3`), a negative cascade root
vector with `X² = 0`. Define `φ ∈ Coord K` by `g ↦ (g X g⁻¹)_{21}` (index
`(1, 0)` in `Fin 3`), explicitly `φ = entry 1 2 * σ(entry 0 0)`. Then:
- `φ` equals the orbit pullback of the coordinate `z_{10}` at `X`, hence lies in
  `R_X = k[SL₃]^{J_X}` (and is right-invariant under the full scheme stabilizer
  `C_{SL₃}(X)` on every commutative test algebra).
- `φ ≠ 0`, since evaluating at the permutation matrix `s₂` exchanging
  coordinates `2` and `3` gives `1`.
- Under left translation by the maximal torus `T`, `φ` has weight `α₁`, whereas
  `w₀(α₁) = -α₂ ≠ -α₁`, so `α₁ ∉ Γ`. Thus the highest-weight restriction does
  not apply to all torus weights of `R_X`.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
open AffineGroup CharTwo.Lattice
variable (K : Type) [Field K] [CharP K 2]

/-- The negative cascade root vector `X = E_{31}` (0-indexed `(2, 0)`). -/
def X_lie : (group K).lie := rootLie K (show (2 : Fin 3) ≠ 0 by decide)

theorem X_lie_val : (lieEquiv K (X_lie K)).val = Matrix.single 2 0 1 :=
  lieEquiv_rootLie K _

theorem X_lie_ne_zero : X_lie K ≠ 0 := rootLie_ne_zero K _

theorem X_rsq : (group K).rsq (X_lie K) = 0 := by
  apply (lieEquiv K).injective
  apply Subtype.ext
  rw [lie_rsq, X_lie_val, map_zero]
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Matrix.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.2.trans h2.1.symm) (by decide)
  all_goals simp

theorem X_neg_cascade (t : TorusPoints K 2) :
    (conjugate ((stdTorus K).τ t)⁻¹).tangent (X_lie K) =
      (character (-α₁₂) t : K) • X_lie K := by
  rw [X_lie, rootLie_conj_torus]
  congr 1
  simp only [diagMat_apply, ite_true, character, Fin.prod_univ_two, α₁₂, Pi.neg_apply,
    Units.val_mul, Pi.inv_apply, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  have hcast : (t 0 * t 1)⁻¹ * (t 0)⁻¹ = t 0 ^ (-2 : ℤ) * t 1 ^ (-1 : ℤ) := by
    rw [mul_inv_rev, zpow_neg, zpow_neg, zpow_two, zpow_one, mul_inv_rev]
    rw [mul_comm (t 1)⁻¹ (t 0)⁻¹]
    ac_rfl
  exact congrArg (fun u : Kˣ => (u : K)) hcast

/-- The regular function `φ(g) = (g X g⁻¹)_{21}` (0-indexed `(1, 0)`). -/
def φ : Coord K := entry K 1 2 * (group K).σ (entry K 0 0)

omit [CharP K 2] in
theorem φ_eval {R : Type} [CommRing R] [Algebra K R] (g : (group K).Point R) :
    g.eval (φ K) =
      ((points K R g).val * Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : R) *
        (points K R g⁻¹).val) 1 0 := by
  rw [φ, map_mul, ← Point.inv_eval, ← points_entry, ← points_entry]
  change points K R g 1 2 * points K R g⁻¹ 0 0 =
    ∑ r : Fin 3, (∑ k : Fin 3, points K R g 1 k *
      Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : R) k r) * points K R g⁻¹ r 0
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 2]
    · simp
    · intro k _ hk2; simp [hk2.symm]
    · intro h; exact absurd (Finset.mem_univ 2) h
  · intro r _ hr0
    have hsum : ∑ k : Fin 3, points K R g 1 k * Matrix.single 2 0 (1 : R) k r = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hr0.symm]
    rw [hsum, zero_mul]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- The regular coordinate `z_{ij}` on the reduced restricted nullcone. -/
def coneEntry (i j : Fin 3) : (group K).Cone := (group K).polyD.restrict (Z K i j)

theorem φ_eq_orbitAt :
    φ K = ((group K).coneAction (reductive K).smooth).orbitAt
      (coneEval (X_lie K) (X_rsq K)) (coneEntry K 1 0) := by
  let Y := (group K).coneAction (reductive K).smooth
  let y := coneEval (X_lie K) (X_rsq K)
  have hgen : (group K).generic.eval (φ K) = (group K).generic.eval (Y.orbitAt y (coneEntry K 1 0)) := by
    rw [φ_eval]
    have hoc : (group K).generic.eval (Y.orbitAt y (coneEntry K 1 0)) =
        (Y.point ((Algebra.ofId K (Coord K)).comp y) (group K).generic⁻¹) (coneEntry K 1 0) := by
      have h := DFunLike.congr_fun
        (Y.orbitAt_comp y (group K).generic) (coneEntry K 1 0)
      exact h
    rw [hoc, coneEntry]
    change _ = (group K).vector ((Y.point ((Algebra.ofId K (Coord K)).comp y)
      (group K).generic⁻¹).comp (group K).polyD.restrict) (entry K 1 0)
    rw [(group K).cone_point (reductive K).smooth, adj_entry, inv_inv]
    have htan : (tangent K (Coord K) (((Algebra.ofId K (Coord K)).comp y).comp
        (group K).polyD.restrict)).val =
        Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : Coord K) := by
      ext i j
      change algebraMap K (Coord K) (y ((group K).polyD.restrict (Z K i j))) = _
      rw [coneEval_poly, at_jet]
      change algebraMap K (Coord K) ((lieEquiv K (X_lie K)).val i j) = _
      rw [X_lie_val]
      simp only [Matrix.single_apply]
      split_ifs <;> simp
    rw [htan]
  exact hgen

theorem φ_rightFixed_scheme :
    ((((group K).coneAction (reductive K).smooth).schemeStabilizer
      (coneEval (X_lie K) (X_rsq K))).incl).RightFixed (φ K) := by
  let Y := (group K).coneAction (reductive K).smooth
  let y := coneEval (X_lie K) (X_rsq K)
  intro S _ _ g j
  rw [φ_eq_orbitAt]
  let p := (Algebra.ofId K S).comp y
  have hj : Y.point p (((Y.schemeStabilizer y).incl.point j)⁻¹) = p :=
    (Y.schemeStabilizer_test y _).mp ⟨j, rfl⟩
  have h1 := DFunLike.congr_fun (Y.orbitAt_comp y (g * (Y.schemeStabilizer y).incl.point j))
    (coneEntry K 1 0)
  have h2 := DFunLike.congr_fun (Y.orbitAt_comp y g) (coneEntry K 1 0)
  rw [AlgHom.comp_apply] at h1 h2
  rw [h1, h2, mul_inv_rev, Y.point_mul, hj]

theorem φ_mem_R_X [IsAlgClosed K] :
    φ K ∈ ((group K).coneAction (reductive K).smooth).reducedRight
      (coneEval (X_lie K) (X_rsq K)) := by
  let Y := (group K).coneAction (reductive K).smooth
  let y := coneEval (X_lie K) (X_rsq K)
  rw [Y.reducedRight_eq y ((group K).separating_of_smooth (reductive K).smooth),
    AffineGroup.mem_rightInvariants]
  intro h hh
  have hS : h ∈ ((Y.schemeStabilizer y).incl.point (R := K)).range := by
    rw [SubgroupEquations.range, Y.schemeStabilizer_field]
    exact hh
  obtain ⟨j, rfl⟩ := hS
  apply (group K).separating_of_smooth (reductive K).smooth
  intro g
  change (group K).regular ((group K).regularR _ (φ K)) g = g.eval (φ K)
  rw [(group K).regular_right]
  exact φ_rightFixed_scheme K K g j

theorem φ_eval_s2 : (s2Pt K).eval (φ K) = 1 := by
  rw [φ_eval]
  have hs : points K K (s2Pt K) = s2Mat K := MulEquiv.apply_symm_apply _ _
  have hsi : points K K (s2Pt K)⁻¹ = s2Mat K := by rw [map_inv, hs, s2Mat_inv]
  rw [hs, hsi]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, s2Mat]
  simp

theorem φ_ne_zero : φ K ≠ 0 := by
  intro h
  have he := congrArg (fun a => (s2Pt K).eval a) h
  rw [φ_eval_s2, map_zero] at he
  exact one_ne_zero he

theorem φ_left_weight [IsAlgClosed K] (t : TorusPoints K 2) :
    (group K).regularL ((stdTorus K).τ t) (φ K) = (character α₁ t : K) • φ K := by
  apply (group K).separating_of_smooth (reductive K).smooth
  intro g
  change (group K).regular ((group K).regularL ((stdTorus K).τ t) (φ K)) g =
    (group K).regular ((character α₁ t : K) • φ K) g
  rw [(group K).regular_left, map_smul, Pi.smul_apply, smul_eq_mul]
  change (((stdTorus K).τ t)⁻¹ * g).eval (φ K) = (character α₁ t : K) * g.eval (φ K)
  rw [φ_eval, φ_eval, map_mul, map_inv, mul_inv_rev, inv_inv, map_mul]
  have ht1 : points K K ((stdTorus K).τ t) = diagMat K t :=
    Matrix.SpecialLinearGroup.ext _ _ (stdTorus_apply K t)
  have hti : (diagMat K t)⁻¹ = diagMat K t⁻¹ := (map_inv (diagHom K) t).symm
  rw [ht1, hti]
  have hleft :
      ((diagMat K t⁻¹).val * (points K K g).val * Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : K) *
        ((points K K g⁻¹).val * (diagMat K t).val)) 1 0 =
      (diagMat K t⁻¹ 1 1 * diagMat K t 0 0) *
        ((points K K g).val * Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : K) *
          (points K K g⁻¹).val) 1 0 := by
    have hmul :
        (diagMat K t⁻¹).val * (points K K g).val * Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : K) *
          ((points K K g⁻¹).val * (diagMat K t).val) =
        (diagMat K t⁻¹).val * ((points K K g).val * Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : K) *
          (points K K g⁻¹).val) * (diagMat K t).val := by
      simp only [Matrix.mul_assoc]
    rw [hmul]
    set A : Matrix (Fin 3) (Fin 3) K :=
      (points K K g).val * Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : K) * (points K K g⁻¹).val
    change ∑ r : Fin 3, (∑ k : Fin 3, diagMat K t⁻¹ 1 k * A k r) * diagMat K t r 0 = _
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · ring
      · intro k _ hk1; rw [diagMat_apply, ite_eq_right (Ne.symm hk1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · intro r _ hr0; rw [diagMat_apply, ite_eq_right hr0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  change (((diagMat K t⁻¹).val * (points K K g).val) *
    Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : K) *
    ((points K K g⁻¹).val * (diagMat K t).val)) 1 0 = _
  rw [hleft]
  congr 1
  simp [diagMat_apply, character, Fin.prod_univ_two, α₁]
  ring

theorem α₁_not_mem_Γ [Infinite K] : α₁ ∉ (stdData K).Γ := by
  rw [stdData_mem_Γ]
  decide

theorem remark_slthree [IsAlgClosed K] :
    φ K ∈ ((group K).coneAction (reductive K).smooth).reducedRight
      (coneEval (X_lie K) (X_rsq K)) ∧
    φ K ≠ 0 ∧
    (∀ t : TorusPoints K 2,
      (group K).regularL ((stdTorus K).τ t) (φ K) = (character α₁ t : K) • φ K) ∧
    (stdData K).w₀ α₁ = -α₂ ∧
    α₁ ∉ (stdData K).Γ :=
  ⟨φ_mem_R_X K, φ_ne_zero K, φ_left_weight K, w0Equiv_α₁, α₁_not_mem_Γ K⟩

end
end CharTwo.SL3
