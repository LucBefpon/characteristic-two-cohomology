import Extension.RootWeights
import Extension.ConstantRees
import CharTwo.VertexOrbit
import CharTwo.LocalToralSquare
import CharTwo.LocalGradeAction
import CharTwo.SymbolVelocity
import CharTwo.SymbolRootDimension
import CharTwo.PointSeparation

/-!
# Rank-one `n`-compatibility, classification-free rigidity (`lem:rigid`), and unconditional uniqueness of the Theorem A splitting `φ`

This module establishes:
1. **Rank-one identities & canonical `n`-compatible rescaling** (for every `α ∈ R⁺`):
   - `Root.n_conj_plus`: `r.n * r.plus.u x * r.n = r.minus.u x` (derived purely from `r.gauss`
     via a primitive cube root of unity in char 2).
   - `Root.q r t := r.plus.u 1 * r.minus.u t * r.plus.u 1`: additive involution subgroup with
     `q(1) = r.n` and `q(t) = r.minus.u 1 * r.plus.u t * r.minus.u 1`.
   - `Parameter.unique_up_to_scale`: any two root parameters of the same root differ by a scalar.
   - `Root.exists_n_compatible` & `Root.n_compatible_unique`: for every `α ∈ R⁺`, there is a
     **unique** `n`-compatible `r' : d.Root α` satisfying `n * r'.plus.u t * n = r'.minus.u t`;
     its `q_α(t)` (and in particular `r'.n`) centralizes `n`, and conjugation by `r'_α.n` carries
     `r'_β` to `r'_{s_α β}` identically (canonical sign-free char-2 pinning on `R`!).
2. **Classification-free rigidity at `n` (`rigidity_at_n`) and Lemma `lem:rigid` (`lem_rigid_at_n`)**:
   - No nonzero `J_n`-fixed vector `v ∈ G.lie` maps under `Ad(u)` to a pure `η`-weight `-4` vector.
   - Any two `J_n`-fixed restricted-nullcone vectors `v₁, v₂ ∈ N` whose `Ad(u)` images have the
     same `η`-weight `-2` components are equal (`v₁ = v₂`).
3. **Induced equivariant point map `ψ_φ` and unconditional uniqueness of `IsSplitting`**:
   - Any equivariant algebra isomorphism `φ : G.FirstExt ≃ₐ[K] G.T` over `[IsAlgClosed K]` induces
     a `G(K)`-equivariant map `ψ_φ : {g // g^2 = 1} → {v // G.rsq v = 0}` uniquely characterized
     by evaluating `φ`.
   - **`IsSplitting.unique`**: over **every** characteristic-two field `K` (algebraically closed,
     perfect, or imperfect), any two Theorem A splittings `φ₁, φ₂ : G.FirstExt ≃ₐ[K] G.T` are
     equal (`φ₁ = φ₂`).
-/

namespace CharTwo.Extension.Rigidity
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.RootWeights
open CharTwo.Extension.ConstantRees Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ### Part 1: Rank-one identities and canonical `n`-compatible rescaling -/

section RankOne

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem exists_cube_root_primitive [IsAlgClosed K] :
    ∃ ω : Kˣ, (ω : K) ^ 2 + (ω : K) + 1 = 0 ∧ (ω : K) ^ 3 = 1 ∧ (ω⁻¹ : Kˣ) = ω ^ 2 := by
  let P : K[X] := X ^ 2 + X + 1
  have hP_deg : P.natDegree = 2 := by
    have h1 : (X ^ 2 + X : K[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_X, natDegree_X_pow]; omega
    rw [show P = (X ^ 2 + X) + 1 from rfl, natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_one, h1]; omega
  have hdeg : P.degree ≠ 0 := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)), hP_deg]
    exact by decide
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root P hdeg
  have hrel : ω ^ 2 + ω + 1 = 0 := by
    simpa [P, eval_add, eval_pow, eval_X, eval_one] using hω
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), zero_add, zero_add] at hrel
    exact one_ne_zero hrel
  have hsq : ω ^ 2 = ω + 1 := by
    have h : ω ^ 2 + (ω + 1) = 0 := by rwa [← add_assoc]
    have h' := congrArg (· + (ω + 1)) h
    rwa [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h'
  have hcube : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω * ω ^ 2 := by ring
      _ = ω * (ω + 1) := by rw [hsq]
      _ = ω ^ 2 + ω := by ring
      _ = (ω + 1) + ω := by rw [hsq]
      _ = 1 := by rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  let ωu : Kˣ := Units.mk0 ω hω0
  have hinv : ωu⁻¹ = ωu ^ 2 := by
    apply Units.ext
    apply inv_eq_of_mul_eq_one_right
    change ω * ω ^ 2 = 1
    simpa [pow_succ, mul_comm] using hcube
  exact ⟨ωu, hrel, hcube, hinv⟩

theorem Root.n_sq {a : F.P} (r : d.Root a) : r.n * r.n = 1 := by
  nth_rw 1 [← r.inv]
  exact inv_mul_cancel _

theorem Root.n_conj_plus [IsAlgClosed K] {a : F.P} (r : d.Root a) (ha : a ∈ d.roots) (x : K) :
    r.n * r.plus.u x * r.n = r.minus.u x := by
  by_cases hx : x = 0
  · subst hx
    rw [r.plus.zero, mul_one, Root.n_sq r, r.minus.zero]
  obtain ⟨ω, hω_rel, hω_cube, hω_inv⟩ := exists_cube_root_primitive (K := K)
  have hω_sq : (ω : K) ^ 2 = (ω : K) + 1 := by
    have h : (ω : K) ^ 2 + ((ω : K) + 1) = 0 := by rwa [← add_assoc]
    have h' := congrArg (· + ((ω : K) + 1)) h
    rwa [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h'
  have hω_inv_val : (↑(ω⁻¹) : K) = (ω : K) + 1 := by
    rw [hω_inv, Units.val_pow_eq_pow_val, hω_sq]
  have hω_add : (ω : K) + (↑(ω⁻¹) : K) = 1 := by
    rw [hω_inv_val, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let ru : Kˣ := Units.mk0 x hx
  let s : Kˣ := ω * ru
  let t : Kˣ := ru
  let st : Kˣ := ω⁻¹ * ru
  let h : Kˣ → G.Point K := fun z => F.T.τ (cocharacter (d.coroot a) z)
  have h_mul : ∀ u v : Kˣ, h (u * v) = h u * h v := fun u v => by
    dsimp only [h]
    rw [← map_mul]
    congr 1
    funext i
    exact mul_zpow _ _ _
  have h_one : h 1 = 1 := by
    dsimp only [h]
    have : cocharacter (d.coroot a) (1 : Kˣ) = 1 := funext fun _ => one_zpow _
    rw [this, map_one]
  have h_scales : ∀ (z : Kˣ) (y : K),
      h z * r.plus.u y = r.plus.u ((z : K) ^ 2 * y) * h z := fun z y => by
    have hs := r.plus.scales (cocharacter (d.coroot a) z) y
    rw [character_pair, (d.reflection a ha).1, zpow_two, Units.val_mul, ← sq] at hs
    calc h z * r.plus.u y = (h z * r.plus.u y * (h z)⁻¹) * h z := by rw [inv_mul_cancel_right]
      _ = r.plus.u ((z : K) ^ 2 * y) * h z := by rw [hs]
  have h_n : ∀ z : Kˣ, h z * r.n = r.n * h z⁻¹ := fun z => by
    have hc := r.conjugate_n (cocharacter (d.coroot a) z)
    rw [character_pair, (d.reflection a ha).1] at hc
    have hpow : cocharacter (d.coroot a) ((z ^ (2 : ℤ))⁻¹) =
        cocharacter (d.coroot a) z⁻¹ * cocharacter (d.coroot a) z⁻¹ := by
      funext i
      simp only [cocharacter, Pi.mul_apply, zpow_two, mul_inv, mul_zpow]
    calc h z * r.n = (h z * r.n * (h z)⁻¹) * h z := by rw [inv_mul_cancel_right]
      _ = r.n * h ((z ^ (2 : ℤ))⁻¹) * h z := by rw [hc]
      _ = r.n * (h z⁻¹ * h z⁻¹ * h z) := by
          dsimp only [h]; rw [hpow, map_mul, mul_assoc]
      _ = r.n * h z⁻¹ := by rw [mul_assoc (h z⁻¹), ← h_mul, inv_mul_cancel, h_one, mul_one]
  have hst_sum : (s : K) + (t : K) = (st : K) := by
    change (ω : K) * x + x = (↑(ω⁻¹) : K) * x
    rw [hω_inv_val, add_mul, one_mul]
  have hadd : r.minus.u (s : K) * r.minus.u (t : K) = r.minus.u (st : K) := by
    rw [← r.minus.add, hst_sum]
  rw [r.gauss s, r.gauss t, r.gauss st] at hadd
  have h1 := congrArg (fun g => r.plus.u (↑(s⁻¹) : K) * g * r.plus.u (↑(t⁻¹) : K) * h ω) hadd
  have hp_cancel : ∀ y : K, r.plus.u y * r.plus.u y = 1 := fun y => by
    rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
  have h_s_t : (s : K) ^ 2 * ((↑(s⁻¹) : K) + (↑(t⁻¹) : K)) = x := by
    have hsi : (↑(s⁻¹) : K) = (↑(ω⁻¹) : K) * x⁻¹ := by simp [s, ru, mul_comm]
    have hti : (↑(t⁻¹) : K) = x⁻¹ := by simp [t, ru]
    rw [hsi, hti]
    change ((ω : K) * x) ^ 2 * ((↑(ω⁻¹) : K) * x⁻¹ + x⁻¹) = x
    have hstep : (↑(ω⁻¹) : K) * x⁻¹ + x⁻¹ = (ω : K) * x⁻¹ := by
      rw [hω_inv_val, add_mul, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hstep]
    calc ((ω : K) * x) ^ 2 * ((ω : K) * x⁻¹) = (ω : K) ^ 3 * (x * (x * x⁻¹)) := by ring
      _ = 1 * (x * 1) := by rw [hω_cube, mul_inv_cancel₀ hx]
      _ = x := by ring
  have hLHS : r.plus.u (↑(s⁻¹) : K) *
      (r.plus.u (↑(s⁻¹) : K) * r.n * h s * r.plus.u (↑(s⁻¹) : K) *
        (r.plus.u (↑(t⁻¹) : K) * r.n * h t * r.plus.u (↑(t⁻¹) : K))) *
      r.plus.u (↑(t⁻¹) : K) * h ω = r.n * r.plus.u x * r.n := by
    have hst_inv : s⁻¹ * t * ω = 1 := by simp [s, t, mul_comm, mul_left_comm]
    calc r.plus.u (↑(s⁻¹) : K) *
          (r.plus.u (↑(s⁻¹) : K) * r.n * h s * r.plus.u (↑(s⁻¹) : K) *
            (r.plus.u (↑(t⁻¹) : K) * r.n * h t * r.plus.u (↑(t⁻¹) : K))) *
          r.plus.u (↑(t⁻¹) : K) * h ω
        = (r.plus.u (↑(s⁻¹) : K) * r.plus.u (↑(s⁻¹) : K)) * r.n *
            (h s * (r.plus.u (↑(s⁻¹) : K) * r.plus.u (↑(t⁻¹) : K))) * r.n *
            h t * (r.plus.u (↑(t⁻¹) : K) * r.plus.u (↑(t⁻¹) : K)) * h ω := by
          simp only [mul_assoc]
      _ = r.n * (h s * r.plus.u ((↑(s⁻¹) : K) + (↑(t⁻¹) : K))) * r.n * h t * h ω := by
          rw [hp_cancel, hp_cancel, one_mul, mul_one, ← r.plus.add]
      _ = r.n * r.plus.u ((s : K) ^ 2 * ((↑(s⁻¹) : K) + (↑(t⁻¹) : K))) *
            (h s * r.n) * h t * h ω := by
          rw [h_scales]; simp only [mul_assoc]
      _ = r.n * r.plus.u x * r.n * (h s⁻¹ * h t * h ω) := by
          rw [h_s_t, h_n]; simp only [mul_assoc]
      _ = r.n * r.plus.u x * r.n * h (s⁻¹ * t * ω) := by rw [← h_mul, ← h_mul]
      _ = r.n * r.plus.u x * r.n := by rw [hst_inv, h_one, mul_one]
  have h_s_st : (↑(s⁻¹) : K) + (↑(st⁻¹) : K) = (↑(ru⁻¹) : K) := by
    have h1' : (↑(s⁻¹) : K) = (↑(ω⁻¹) : K) * (↑(ru⁻¹) : K) := by simp [s, mul_comm]
    have h2' : (↑(st⁻¹) : K) = (ω : K) * (↑(ru⁻¹) : K) := by simp [st, mul_comm]
    rw [h1', h2', ← add_mul, add_comm, hω_add, one_mul]
  have h_st_t : (↑(st⁻¹) : K) + (↑(t⁻¹) : K) = (↑(ω⁻¹) : K) * (↑(ru⁻¹) : K) := by
    have h2' : (↑(st⁻¹) : K) = (ω : K) * (↑(ru⁻¹) : K) := by simp [st, mul_comm]
    rw [h2']
    change (ω : K) * (↑(ru⁻¹) : K) + (↑(ru⁻¹) : K) = (↑(ω⁻¹) : K) * (↑(ru⁻¹) : K)
    rw [hω_inv_val, add_mul, one_mul]
  have h_move_ω : r.plus.u ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K)) * h ω =
      h ω * r.plus.u (↑(ru⁻¹) : K) := by
    have hs' := h_scales ω⁻¹ ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K))
    have harg : (↑(ω⁻¹) : K) ^ 2 * ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K)) = (↑(ru⁻¹) : K) := by
      have hcube_inv : (↑(ω⁻¹) : K) ^ 3 = 1 := by
        rw [← Units.val_pow_eq_pow_val, inv_pow, ← Units.val_one]
        congr 1
        exact inv_eq_one.mpr (Units.ext hω_cube)
      calc (↑(ω⁻¹) : K) ^ 2 * ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K))
          = (↑(ω⁻¹) : K) ^ 3 * (↑(ru⁻¹) : K) := by ring
        _ = (↑(ru⁻¹) : K) := by rw [hcube_inv, one_mul]
    rw [harg] at hs'
    calc r.plus.u ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K)) * h ω
        = h ω * (h ω⁻¹ * r.plus.u ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K))) * h ω := by
          rw [← mul_assoc (h ω), ← h_mul, mul_inv_cancel, h_one, one_mul]
      _ = h ω * r.plus.u (↑(ru⁻¹) : K) * (h ω⁻¹ * h ω) := by
          rw [hs']; simp only [mul_assoc]
      _ = h ω * r.plus.u (↑(ru⁻¹) : K) := by rw [← h_mul, inv_mul_cancel, h_one, mul_one]
  have hRHS : r.plus.u (↑(s⁻¹) : K) *
      (r.plus.u (↑(st⁻¹) : K) * r.n * h st * r.plus.u (↑(st⁻¹) : K)) *
      r.plus.u (↑(t⁻¹) : K) * h ω = r.minus.u x := by
    have hst_ω : st * ω = ru := by simp [st, mul_comm]
    calc r.plus.u (↑(s⁻¹) : K) *
          (r.plus.u (↑(st⁻¹) : K) * r.n * h st * r.plus.u (↑(st⁻¹) : K)) *
          r.plus.u (↑(t⁻¹) : K) * h ω
        = (r.plus.u (↑(s⁻¹) : K) * r.plus.u (↑(st⁻¹) : K)) * r.n * h st *
            ((r.plus.u (↑(st⁻¹) : K) * r.plus.u (↑(t⁻¹) : K)) * h ω) := by
          simp only [mul_assoc]
      _ = r.plus.u (↑(ru⁻¹) : K) * r.n * h st *
            (r.plus.u ((↑(ω⁻¹) : K) * (↑(ru⁻¹) : K)) * h ω) := by
          rw [← r.plus.add, h_s_st, ← r.plus.add, h_st_t]
      _ = r.plus.u (↑(ru⁻¹) : K) * r.n * (h st * h ω) * r.plus.u (↑(ru⁻¹) : K) := by
          rw [h_move_ω]; simp only [mul_assoc]
      _ = r.plus.u (↑(ru⁻¹) : K) * r.n * h ru * r.plus.u (↑(ru⁻¹) : K) := by
          rw [← h_mul, hst_ω]
      _ = r.minus.u x := by simpa [ru] using (r.gauss ru).symm
  exact hLHS.symm.trans (h1.trans hRHS)

theorem Root.n_conj_minus [IsAlgClosed K] {a : F.P} (r : d.Root a) (ha : a ∈ d.roots) (x : K) :
    r.n * r.minus.u x * r.n = r.plus.u x := by
  rw [← Root.n_conj_plus r ha x]
  calc r.n * (r.n * r.plus.u x * r.n) * r.n
      = (r.n * r.n) * r.plus.u x * (r.n * r.n) := by simp only [mul_assoc]
    _ = r.plus.u x := by rw [Root.n_sq r, one_mul, mul_one]

/-- The additive rank-one subgroup `q_α(t) = u_+(1) u_-(t) u_+(1)` centralizing `r.n`. -/
def Root.q {a : F.P} (r : d.Root a) (t : K) : G.Point K :=
  r.plus.u 1 * r.minus.u t * r.plus.u 1

theorem Root.q_zero {a : F.P} (r : d.Root a) : Root.q r 0 = 1 := by
  rw [Root.q, r.minus.zero, mul_one, ← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]

theorem Root.q_one {a : F.P} (r : d.Root a) : Root.q r 1 = r.n :=
  r.representative.symm

theorem Root.q_add {a : F.P} (r : d.Root a) (s t : K) :
    Root.q r (s + t) = Root.q r s * Root.q r t := by
  rw [Root.q, Root.q, Root.q, r.minus.add]
  have hp : r.plus.u 1 * r.plus.u 1 = 1 := by
    rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
  calc r.plus.u 1 * (r.minus.u s * r.minus.u t) * r.plus.u 1
      = r.plus.u 1 * r.minus.u s * (r.plus.u 1 * r.plus.u 1) * r.minus.u t * r.plus.u 1 := by
        rw [hp, mul_one]; simp only [mul_assoc]
    _ = (r.plus.u 1 * r.minus.u s * r.plus.u 1) * (r.plus.u 1 * r.minus.u t * r.plus.u 1) := by
        simp only [mul_assoc]

theorem Root.q_inv {a : F.P} (r : d.Root a) (t : K) : (Root.q r t)⁻¹ = Root.q r t := by
  apply inv_eq_of_mul_eq_one_right
  rw [← Root.q_add r, CharTwo.add_self_eq_zero, Root.q_zero r]

theorem Root.q_symm [IsAlgClosed K] {a : F.P} (r : d.Root a) (ha : a ∈ d.roots) (t : K) :
    Root.q r t = r.minus.u 1 * r.plus.u t * r.minus.u 1 := by
  have hp : r.plus.u 1 * r.plus.u 1 = 1 := by
    rw [← r.plus.add, CharTwo.add_self_eq_zero, r.plus.zero]
  have hmid : r.plus.u 1 * r.plus.u t * r.plus.u 1 = r.plus.u t := by
    rw [← r.plus.add, ← r.plus.add, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have key : r.plus.u 1 * (r.minus.u 1 * r.plus.u t * r.minus.u 1) * r.plus.u 1 = r.minus.u t := by
    calc r.plus.u 1 * (r.minus.u 1 * r.plus.u t * r.minus.u 1) * r.plus.u 1
        = (r.plus.u 1 * r.minus.u 1 * r.plus.u 1) * (r.plus.u 1 * r.plus.u t * r.plus.u 1) *
            (r.plus.u 1 * r.minus.u 1 * r.plus.u 1) := by
          simp only [mul_assoc]
          have h1 : r.plus.u 1 * (r.plus.u 1 * (r.plus.u t * (r.plus.u 1 * (r.plus.u 1 *
              (r.minus.u 1 * r.plus.u 1))))) = r.plus.u t * (r.minus.u 1 * r.plus.u 1) := by
            rw [← mul_assoc (r.plus.u 1) (r.plus.u 1), hp, one_mul,
              ← mul_assoc (r.plus.u 1) (r.plus.u 1), hp, one_mul]
          rw [h1]
      _ = r.n * r.plus.u t * r.n := by rw [← r.representative, hmid]
      _ = r.minus.u t := Root.n_conj_plus r ha t
  calc Root.q r t = r.plus.u 1 * r.minus.u t * r.plus.u 1 := rfl
    _ = r.plus.u 1 * (r.plus.u 1 * (r.minus.u 1 * r.plus.u t * r.minus.u 1) * r.plus.u 1) *
          r.plus.u 1 := by rw [key]
    _ = (r.plus.u 1 * r.plus.u 1) * (r.minus.u 1 * r.plus.u t * r.minus.u 1) *
          (r.plus.u 1 * r.plus.u 1) := by simp only [mul_assoc]
    _ = r.minus.u 1 * r.plus.u t * r.minus.u 1 := by rw [hp, one_mul, mul_one]

/-- Rescaling a rank-one root datum `r : d.Root a` by `lam : Kˣ`. -/
def Root.rescale {a : F.P} (r : d.Root a) (lam : Kˣ) : d.Root a where
  plus :=
    { u := fun t => r.plus.u ((↑(lam⁻¹) : K) * t)
      zero := by rw [mul_zero, r.plus.zero]
      add := fun x y => by rw [mul_add, r.plus.add]
      regular := fun f => by
        obtain ⟨P, hP⟩ := r.plus.regular f
        exact ⟨P.comp (C (↑(lam⁻¹) : K) * X), fun x => by
          rw [eval_comp, eval_mul, eval_C, eval_X, hP]⟩
      scales := fun t x => by rw [r.plus.scales, mul_left_comm] }
  minus :=
    { u := fun t => r.minus.u ((lam : K) * t)
      zero := by rw [mul_zero, r.minus.zero]
      add := fun x y => by rw [mul_add, r.minus.add]
      regular := fun f => by
        obtain ⟨P, hP⟩ := r.minus.regular f
        exact ⟨P.comp (C (lam : K) * X), fun x => by
          rw [eval_comp, eval_mul, eval_C, eval_X, hP]⟩
      scales := fun t x => by rw [r.minus.scales, mul_left_comm] }
  positive := fun x => r.positive _
  negative := fun x => r.negative _
  n := r.n * F.T.τ (cocharacter (d.coroot a) lam)
  gauss := fun z => by
    change r.minus.u ((lam : K) * (z : K)) =
      r.plus.u ((↑(lam⁻¹) : K) * (↑(z⁻¹) : K)) *
        (r.n * F.T.τ (cocharacter (d.coroot a) lam)) *
        F.T.τ (cocharacter (d.coroot a) z) *
        r.plus.u ((↑(lam⁻¹) : K) * (↑(z⁻¹) : K))
    have hco : F.T.τ (cocharacter (d.coroot a) lam) * F.T.τ (cocharacter (d.coroot a) z) =
        F.T.τ (cocharacter (d.coroot a) (lam * z)) := by
      rw [← map_mul]
      congr 1
      funext i
      exact (mul_zpow _ _ _).symm
    have hinv : (↑(lam⁻¹) : K) * (↑(z⁻¹) : K) = (↑((lam * z)⁻¹) : K) := by
      rw [mul_inv, Units.val_mul, mul_comm]
    rw [hinv]
    calc r.minus.u ((lam : K) * (z : K))
        = r.plus.u (↑((lam * z)⁻¹) : K) * r.n *
            F.T.τ (cocharacter (d.coroot a) (lam * z)) * r.plus.u (↑((lam * z)⁻¹) : K) :=
          r.gauss (lam * z)
      _ = r.plus.u (↑((lam * z)⁻¹) : K) * (r.n * F.T.τ (cocharacter (d.coroot a) lam)) *
            F.T.τ (cocharacter (d.coroot a) z) * r.plus.u (↑((lam * z)⁻¹) : K) := by
          rw [← hco]; simp only [mul_assoc]

section ParameterUniqueness

variable [Infinite K] [Algebra.FiniteType K A]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem signed_multiple_zero (hsupp : d.RootSupport) (hnod : d.NoDouble)
    {b : F.P} (hb : b ∈ d.signedRoots) (n : ℕ) (hn : 2 ≤ n) {v : G.lie}
    (hv : F.T.Weight ((n : ℤ) • b) v) : v = 0 := by
  rcases (d.mem_signedRoots b).mp hb with hpos | hneg
  · exact hsupp.multiple hnod hpos n hn v hv
  · have hpos_ht : 0 < d.height (-b) := hsupp.positive (-b) hneg
    have hneg_ht : d.height ((n : ℤ) • b) < 0 := by
      have h1 : d.height ((n : ℤ) • b) = -(n : ℤ) * d.height (-b) := by
        have hb' : (n : ℤ) • b = -((n : ℤ) • (-b)) := by rw [smul_neg, neg_neg]
        rw [hb', height, neg_pair, smul_pair, height]; ring
      nlinarith
    have hne : (n : ℤ) • b ≠ 0 := fun h0 => by rw [h0, d.height_zero] at hneg_ht; omega
    by_contra hv0
    rcases hsupp _ hne _ hv0 hv with h1 | h2
    · have := hsupp.positive _ h1; omega
    · rw [show -((n : ℤ) • b) = (n : ℤ) • (-b) by rw [smul_neg]] at h2
      exact hnod.multiple hneg n hn h2

omit [Infinite K] [Algebra.FiniteType K A] in
private theorem lie_add_self (x : G.lie) : x + x = 0 := by
  have h : x + x = (1 + 1 : K) • x := by rw [add_smul, one_smul]
  rw [h, CharTwo.add_self_eq_zero, zero_smul]

/-- Any two root parameters of the same signed root `b ∈ Φ` are scalar multiples of one another. -/
theorem Parameter.unique_up_to_scale (hsupp : d.RootSupport) (hnod : d.NoDouble)
    (hrank : d.RootRank) {b : F.P} (hb : b ∈ d.signedRoots)
    (p₁ p₂ : F.Parameter b) (hp₂ : p₂.vector ≠ 0) :
    ∃ c : K, ∀ t : K, p₁.u t = p₂.u (c * t) := by
  obtain ⟨c, hc⟩ := hrank.spans (d.signedRoot_ne ⟨b, hb⟩) p₂.vector_weight hp₂ p₁.vector_weight
  let p₂c : F.Parameter b :=
    { u := fun t => p₂.u (c * t)
      zero := by rw [mul_zero, p₂.zero]
      add := fun x y => by rw [mul_add, p₂.add]
      regular := fun f => by
        obtain ⟨P, hP⟩ := p₂.regular f
        exact ⟨P.comp (C c * X), fun x => by rw [eval_comp, eval_mul, eval_C, eval_X, hP]⟩
      scales := fun t x => by rw [p₂.scales, mul_left_comm] }
  have hp₂c_vec : p₂c.vector = c • p₂.vector := by
    apply Subtype.ext
    apply Dual.ext
    intro f
    have hpath : p₂c.path.eval f = (p₂.path.eval f).comp (C c * X) := by
      apply Polynomial.funext
      intro t
      rw [← Point.specializeAt_eval, p₂c.path_at, eval_comp, eval_mul, eval_C, eval_X,
        ← Point.specializeAt_eval, p₂.path_at]
    rw [Parameter.vector_apply]
    change (p₂c.path.eval f).coeff 1 = c * p₂.vector.val.lin f
    rw [Parameter.vector_apply, hpath, Arc.coeff_one_comp_mul]
  have hcomm : ∀ x y : K, Commute (p₁.u x) (p₂c.u y) :=
    p₁.commutes p₂c (fun i j hi hj v hv => by
      have hsm : (i : ℤ) • b + (j : ℤ) • b = ((i + j : ℕ) : ℤ) • b := by
        rw [Nat.cast_add, add_smul]
      rw [hsm] at hv
      exact signed_multiple_zero hsupp hnod hb (i + j) (by omega) hv)
  let q : F.Parameter b :=
    { u := fun t => p₁.u t * p₂c.u t
      zero := by rw [p₁.zero, p₂c.zero, mul_one]
      add := fun x y => by
        rw [p₁.add, p₂c.add]
        calc p₁.u x * p₁.u y * (p₂c.u x * p₂c.u y)
            = p₁.u x * (p₁.u y * p₂c.u x) * p₂c.u y := by simp only [mul_assoc]
          _ = p₁.u x * (p₂c.u x * p₁.u y) * p₂c.u y := by rw [(hcomm y x).eq]
          _ = (p₁.u x * p₂c.u x) * (p₁.u y * p₂c.u y) := by simp only [mul_assoc]
      regular := fun f => by
        refine ⟨(p₁.path * p₂c.path).eval f, fun t => ?_⟩
        rw [← Point.specializeAt_eval, map_mul, p₁.path_at, p₂c.path_at]
      scales := fun t x => by
        calc F.T.τ t * (p₁.u x * p₂c.u x) * (F.T.τ t)⁻¹
            = (F.T.τ t * p₁.u x * (F.T.τ t)⁻¹) * (F.T.τ t * p₂c.u x * (F.T.τ t)⁻¹) := by
              simp only [mul_assoc, inv_mul_cancel_left]
          _ = p₁.u ((character b t : K) * x) * p₂c.u ((character b t : K) * x) := by
              rw [p₁.scales, p₂c.scales] }
  have hq_path : q.path = p₁.path * p₂c.path := by
    apply Point.polynomial_ext
    intro t
    rw [q.path_at, map_mul, p₁.path_at, p₂c.path_at]
  have hq_vec : q.vector = 0 := by
    apply Subtype.ext
    have h1 : q.path.pathTerm 1 = q.vector.val := by
      apply Dual.ext; intro f; rw [Point.pathTerm_apply, Parameter.vector_apply]; rfl
    have h2 : p₁.path.pathTerm 1 = p₁.vector.val := by
      apply Dual.ext; intro f; rw [Point.pathTerm_apply, Parameter.vector_apply]; rfl
    have h3 : p₂c.path.pathTerm 1 = p₂c.vector.val := by
      apply Dual.ext; intro f; rw [Point.pathTerm_apply, Parameter.vector_apply]; rfl
    rw [← h1, hq_path,
      Point.pathTerm_mul (by rw [p₁.path_at, p₁.zero]) (by rw [p₂c.path_at, p₂c.zero]),
      h2, h3]
    change (p₁.vector + p₂c.vector).val = (0 : G.lie).val
    rw [hc, hp₂c_vec, lie_add_self]
  have hq_triv := q.degenerate hq_vec (fun n hn v hv => signed_multiple_zero hsupp hnod hb n hn hv)
  refine ⟨c, fun t => ?_⟩
  have ht : p₁.u t * p₂c.u t = 1 := hq_triv t
  have hinv := mul_eq_one_iff_eq_inv.mp ht
  rw [p₂c.involution] at hinv
  exact hinv

/-- Conjugate a root parameter `p : F.Parameter a` by an involution `g` implementing `w` on `T`. -/
def Parameter.conjBy {a b : F.P} (p : F.Parameter a) (g : G.Point K) (w : Module.End ℤ F.P)
    (hw : F.Implements g w) (hg2 : g * g = 1) (hab : w a = b) : F.Parameter b where
  u := fun t => g * p.u t * g
  zero := by rw [p.zero, mul_one, hg2]
  add := fun x y => by
    rw [p.add]
    calc g * (p.u x * p.u y) * g
        = g * p.u x * (g * g) * p.u y * g := by rw [hg2, mul_one]; simp only [mul_assoc]
      _ = (g * p.u x * g) * (g * p.u y * g) := by simp only [mul_assoc]
  regular := fun f => by
    obtain ⟨P, hP⟩ := p.regular ((conjugate g).pull f)
    refine ⟨P, fun t => ?_⟩
    rw [hP]
    change ((conjugate g).point (p.u t)).eval f = _
    rw [conjugate_point]
    have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg2
    have hbase : base K g = g := by ext u; exact Algebra.algebraMap_self_apply _
    rw [hbase, hgi]
  scales := fun t x => by
    obtain ⟨u, hu, hch⟩ := hw t
    have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg2
    have htg : F.T.τ t * g = g * F.T.τ u := by
      calc F.T.τ t * g = (g * g) * F.T.τ t * g := by rw [hg2, one_mul]
        _ = g * (g⁻¹ * F.T.τ t * g) := by rw [hgi]; simp only [mul_assoc]
        _ = g * F.T.τ u := by rw [hu]
    have hgt : g * (F.T.τ t)⁻¹ = (F.T.τ u)⁻¹ * g := by
      have hinv := congrArg Inv.inv htg
      rw [mul_inv_rev, mul_inv_rev, hgi] at hinv
      exact hinv
    calc F.T.τ t * (g * p.u x * g) * (F.T.τ t)⁻¹
        = (F.T.τ t * g) * p.u x * (g * (F.T.τ t)⁻¹) := by simp only [mul_assoc]
      _ = g * (F.T.τ u * p.u x * (F.T.τ u)⁻¹) * g := by rw [htg, hgt]; simp only [mul_assoc]
      _ = g * p.u ((character a u : K) * x) * g := by rw [p.scales]
      _ = g * p.u ((character b t : K) * x) * g := by rw [← hch a, hab]

/-- A rank-one root datum `r : d.Root α` is `n`-compatible if conjugation by `n` swaps its
positive and negative root parameters identically. -/
def Root.NCompatible (n : G.Point K) {α : F.P} (r : d.Root α) : Prop :=
  ∀ t : K, n * r.plus.u t * n = r.minus.u t

variable [IsAlgClosed K]

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Root.NCompatible.conj_minus {n : G.Point K} (hn2 : n * n = 1) {α : F.P} {r : d.Root α}
    (hcomp : Root.NCompatible n r) (t : K) : n * r.minus.u t * n = r.plus.u t := by
  rw [← hcomp t]
  calc n * (n * r.plus.u t * n) * n = (n * n) * r.plus.u t * (n * n) := by simp only [mul_assoc]
    _ = r.plus.u t := by rw [hn2, one_mul, mul_one]

omit [Infinite K] [Algebra.FiniteType K A] in
theorem Root.NCompatible.q_comm {n : G.Point K} (hn2 : n * n = 1) {α : F.P} {r : d.Root α}
    (hα : α ∈ d.roots) (hcomp : Root.NCompatible n r) (t : K) :
    n * Root.q r t * n = Root.q r t := by
  nth_rw 2 [Root.q_symm r hα t]
  rw [Root.q]
  calc n * (r.plus.u 1 * r.minus.u t * r.plus.u 1) * n
      = (n * r.plus.u 1 * n) * (n * r.minus.u t * n) * (n * r.plus.u 1 * n) := by
        simp only [mul_assoc]
        have h1 : n * (n * (r.minus.u t * (n * (n * (r.plus.u 1 * n))))) =
            r.minus.u t * (r.plus.u 1 * n) := by
          rw [← mul_assoc n n, hn2, one_mul, ← mul_assoc n n, hn2, one_mul]
        rw [h1]
    _ = r.minus.u 1 * r.plus.u t * r.minus.u 1 := by
        rw [hcomp 1, hcomp.conj_minus hn2 t]

omit [Infinite K] [Algebra.FiniteType K A] in
theorem Root.NCompatible.n_comm {n : G.Point K} (hn2 : n * n = 1) {α : F.P} {r : d.Root α}
    (hα : α ∈ d.roots) (hcomp : Root.NCompatible n r) : n * r.n * n = r.n := by
  simpa only [Root.q_one r] using hcomp.q_comm hn2 hα 1

theorem Root.exists_n_compatible (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    {n : G.Point K} (hn2 : n * n = 1) (himp : F.Implements n d.w₀.toLinearMap)
    {α : F.P} (hα : α ∈ d.roots) (hneg : d.w₀ α = -α) (r : d.Root α) :
    ∃ r' : d.Root α, Root.NCompatible n r' := by
  let q : F.Parameter (-α) := Parameter.conjBy r.plus n d.w₀.toLinearMap himp hn2 hneg
  have hαs : -α ∈ d.signedRoots := (d.mem_signedRoots (-α)).mpr (Or.inr (by rwa [neg_neg]))
  obtain ⟨c, hc⟩ := Parameter.unique_up_to_scale hsupp hnod hrank hαs q r.minus
    (r.minus_vector hsupp hnod hα)
  have hc0 : c ≠ 0 := by
    intro h0
    apply r.plus_nontrivial hα
    intro t
    have ht : n * r.plus.u t * n = 1 := by
      have := hc t
      change n * r.plus.u t * n = r.minus.u (c * t) at this
      rw [h0, zero_mul, r.minus.zero] at this
      exact this
    calc r.plus.u t = (n * n) * r.plus.u t * (n * n) := by rw [hn2, one_mul, mul_one]
      _ = n * (n * r.plus.u t * n) * n := by simp only [mul_assoc]
      _ = 1 := by rw [ht, mul_one, hn2]
  obtain ⟨lam, hlam⟩ := square_roots K c
  have hlam0 : lam ≠ 0 := fun h0 => hc0 (by rw [← hlam, h0, zero_pow (by decide)])
  let lamu : Kˣ := Units.mk0 lam hlam0
  refine ⟨Root.rescale r lamu, fun t => ?_⟩
  change n * r.plus.u ((↑(lamu⁻¹) : K) * t) * n = r.minus.u (lam * t)
  have ht : n * r.plus.u ((↑(lamu⁻¹) : K) * t) * n = r.minus.u (c * ((↑(lamu⁻¹) : K) * t)) :=
    hc ((↑(lamu⁻¹) : K) * t)
  rw [ht]
  congr 1
  have hli : (↑(lamu⁻¹) : K) = lam⁻¹ := rfl
  rw [hli, ← hlam]
  calc lam ^ 2 * (lam⁻¹ * t) = (lam * (lam * lam⁻¹)) * t := by ring
    _ = lam * t := by rw [mul_inv_cancel₀ hlam0, mul_one]

/-- Uniqueness of `n`-compatible rank-one data in characteristic two: `λ² = 1` forces `λ = 1`.
Works for all central forms including adjoint groups such as `PGL₂`. -/
theorem Root.n_compatible_unique (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    {n : G.Point K} {α : F.P} (hα : α ∈ d.roots)
    {r₁ r₂ : d.Root α} (h₁ : Root.NCompatible n r₁) (h₂ : Root.NCompatible n r₂) :
    (∀ t, r₂.plus.u t = r₁.plus.u t) ∧ (∀ t, r₂.minus.u t = r₁.minus.u t) ∧ r₂.n = r₁.n := by
  have hαs : α ∈ d.signedRoots := (d.mem_signedRoots α).mpr (Or.inl hα)
  obtain ⟨c, hc⟩ := Parameter.unique_up_to_scale hsupp hnod hrank hαs r₂.plus r₁.plus
    (r₁.plus_vector hsupp hnod hα)
  have hc0 : c ≠ 0 := by
    intro h0
    apply r₂.plus_nontrivial hα
    intro t
    rw [hc t, h0, zero_mul, r₁.plus.zero]
  have hcm : ∀ t, r₂.minus.u t = r₁.minus.u (c * t) := fun t => by
    rw [← h₂ t, hc t, h₁ (c * t)]
  let cu : Kˣ := Units.mk0 c hc0
  let h : Kˣ → G.Point K := fun z => F.T.τ (cocharacter (d.coroot α) z)
  have h_mul : ∀ u v : Kˣ, h (u * v) = h u * h v := fun u v => by
    dsimp only [h]; rw [← map_mul]; congr 1; funext i; exact mul_zpow _ _ _
  have h_one : h 1 = 1 := by
    dsimp only [h]
    have : cocharacter (d.coroot α) (1 : Kˣ) = 1 := funext fun _ => one_zpow _
    rw [this, map_one]
  have h_scales : ∀ (z : Kˣ) (y : K),
      h z * r₁.plus.u y * (h z)⁻¹ = r₁.plus.u ((z : K) ^ 2 * y) := fun z y => by
    have hs := r₁.plus.scales (cocharacter (d.coroot α) z) y
    rwa [character_pair, (d.reflection α hα).1, zpow_two, Units.val_mul, ← sq] at hs
  let d₀ : K := c + c⁻¹
  let g : G.Point K := r₁.n * r₂.n
  have hg_eq : ∀ z : Kˣ,
      g = r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * h cu * r₁.plus.u (d₀ * (z : K)) := by
    intro z
    have he1 := r₂.gauss z
    rw [hcm (z : K), hc (↑(z⁻¹) : K)] at he1
    have he2 := r₁.gauss (cu * z)
    have hcz : ((cu * z : Kˣ) : K) = c * (z : K) := rfl
    have hczi : (↑((cu * z)⁻¹) : K) = c⁻¹ * (↑(z⁻¹) : K) := by
      rw [mul_inv, Units.val_mul]; rfl
    rw [hcz, hczi] at he2
    have hcomb := he2.symm.trans he1
    have hp_cancel : ∀ y : K, r₁.plus.u y * r₁.plus.u y = 1 := fun y => by
      rw [← r₁.plus.add, CharTwo.add_self_eq_zero, r₁.plus.zero]
    have hsum : c⁻¹ * (↑(z⁻¹) : K) + c * (↑(z⁻¹) : K) = d₀ * (↑(z⁻¹) : K) := by
      dsimp only [d₀]; ring
    have hstep : r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * r₂.n * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) =
        r₁.n * h (cu * z) := by
      have h' := congrArg (fun u => r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) * u *
          r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))) hcomb
      have hL : r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) *
          (r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) * r₁.n * h (cu * z) *
            r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) =
          r₁.n * h (cu * z) := by
        calc r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) *
              (r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) * r₁.n * h (cu * z) *
                r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))
            = (r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))) *
                r₁.n * h (cu * z) *
                (r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))) := by
              simp only [mul_assoc]
          _ = r₁.n * h (cu * z) := by rw [hp_cancel, one_mul, mul_one]
      have hR : r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) *
          (r₁.plus.u (c * (↑(z⁻¹) : K)) * r₂.n * h z *
            r₁.plus.u (c * (↑(z⁻¹) : K))) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) =
          r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * r₂.n * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) := by
        calc r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) *
              (r₁.plus.u (c * (↑(z⁻¹) : K)) * r₂.n * h z *
                r₁.plus.u (c * (↑(z⁻¹) : K))) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))
            = (r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K)) * r₁.plus.u (c * (↑(z⁻¹) : K))) *
                r₂.n * h z *
                (r₁.plus.u (c * (↑(z⁻¹) : K)) * r₁.plus.u (c⁻¹ * (↑(z⁻¹) : K))) := by
              simp only [mul_assoc]
          _ = r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * r₂.n * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) := by
              rw [← r₁.plus.add, ← r₁.plus.add, hsum, add_comm (c * _), hsum]
      exact (hR.symm.trans h'.symm).trans hL
    have hstep2 : r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * g * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) =
        h (cu * z) := by
      have h' := congrArg (r₁.n * ·) hstep
      have hL : r₁.n * (r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * r₂.n * h z *
          r₁.plus.u (d₀ * (↑(z⁻¹) : K))) =
          r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * g * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) := by
        rw [← Root.n_conj_plus r₁ hα (d₀ * (↑(z⁻¹) : K))]
        dsimp only [g]
        calc r₁.n * (r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * r₂.n * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)))
            = r₁.n * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * (r₁.n * r₁.n) * r₂.n * h z *
                r₁.plus.u (d₀ * (↑(z⁻¹) : K)) := by
              rw [Root.n_sq r₁, mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      have hR : r₁.n * (r₁.n * h (cu * z)) = h (cu * z) := by
        rw [← mul_assoc, Root.n_sq r₁, one_mul]
      exact hL.symm.trans (h'.trans hR)
    have hconj : h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * (h z)⁻¹ = r₁.plus.u (d₀ * (z : K)) := by
      rw [h_scales]
      congr 1
      calc (z : K) ^ 2 * (d₀ * (↑(z⁻¹) : K)) = d₀ * ((z : K) * ((z : K) * (↑(z⁻¹) : K))) := by ring
        _ = d₀ * (z : K) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hm_inv : r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * r₁.minus.u (d₀ * (↑(z⁻¹) : K)) = 1 := by
      rw [← r₁.minus.add, CharTwo.add_self_eq_zero, r₁.minus.zero]
    have hh_comm : h (cu * z) * (h z)⁻¹ = h cu := by
      rw [h_mul, mul_inv_cancel_right]
    have hsolve : g * (h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * (h z)⁻¹) =
        r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * h cu := by
      calc g * (h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K)) * (h z)⁻¹)
          = r₁.minus.u (d₀ * (↑(z⁻¹) : K)) *
              (r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * g * h z * r₁.plus.u (d₀ * (↑(z⁻¹) : K))) *
              (h z)⁻¹ := by
            simp only [mul_assoc]
            rw [← mul_assoc (r₁.minus.u _), hm_inv, one_mul]
        _ = r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * (h (cu * z) * (h z)⁻¹) := by
            rw [hstep2]; simp only [mul_assoc]
        _ = r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * h cu := by rw [hh_comm]
    rw [hconj] at hsolve
    calc g = g * r₁.plus.u (d₀ * (z : K)) * r₁.plus.u (d₀ * (z : K)) := by
          rw [mul_assoc, hp_cancel, mul_one]
      _ = r₁.minus.u (d₀ * (↑(z⁻¹) : K)) * h cu * r₁.plus.u (d₀ * (z : K)) := by rw [hsolve]
  have hd0 : d₀ = 0 := by
    by_contra hd0_ne
    obtain ⟨ω, hω_rel, _, _⟩ := exists_cube_root_primitive (K := K)
    have hω_ne1 : (ω : K) ≠ 1 := by
      intro h1
      rw [h1, one_pow, CharTwo.add_self_eq_zero, zero_add] at hω_rel
      exact one_ne_zero hω_rel
    have h1 := (hg_eq 1).symm.trans (hg_eq ω)
    have heq : (h cu)⁻¹ * r₁.minus.u (d₀ * (1 + (↑(ω⁻¹) : K))) * h cu =
        r₁.plus.u (d₀ * (1 + (ω : K))) := by
      have hm_inv : ∀ y : K, r₁.minus.u y * r₁.minus.u y = 1 := fun y => by
        rw [← r₁.minus.add, CharTwo.add_self_eq_zero, r₁.minus.zero]
      have hp_inv : ∀ y : K, r₁.plus.u y * r₁.plus.u y = 1 := fun y => by
        rw [← r₁.plus.add, CharTwo.add_self_eq_zero, r₁.plus.zero]
      have h2 := congrArg (fun u => (h cu)⁻¹ * r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) * u *
          r₁.plus.u (d₀ * (1 : K))) h1
      have hL : (h cu)⁻¹ * r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) *
          (r₁.minus.u (d₀ * (↑((1 : Kˣ)⁻¹) : K)) * h cu * r₁.plus.u (d₀ * (1 : K))) *
          r₁.plus.u (d₀ * (1 : K)) =
          (h cu)⁻¹ * r₁.minus.u (d₀ * (1 + (↑(ω⁻¹) : K))) * h cu := by
        have harg : d₀ * (↑(ω⁻¹) : K) + d₀ * (↑((1 : Kˣ)⁻¹) : K) =
            d₀ * (1 + (↑(ω⁻¹) : K)) := by simp [mul_add, add_comm]
        calc (h cu)⁻¹ * r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) *
              (r₁.minus.u (d₀ * (↑((1 : Kˣ)⁻¹) : K)) * h cu * r₁.plus.u (d₀ * (1 : K))) *
              r₁.plus.u (d₀ * (1 : K))
            = (h cu)⁻¹ * (r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) *
              r₁.minus.u (d₀ * (↑((1 : Kˣ)⁻¹) : K))) * h cu *
              (r₁.plus.u (d₀ * 1) * r₁.plus.u (d₀ * 1)) := by simp only [mul_assoc]
          _ = (h cu)⁻¹ * r₁.minus.u (d₀ * (1 + (↑(ω⁻¹) : K))) * h cu := by
              rw [← r₁.minus.add, harg, hp_inv, mul_one]
      have hR : (h cu)⁻¹ * r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) *
          (r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) * h cu * r₁.plus.u (d₀ * (ω : K))) *
          r₁.plus.u (d₀ * (1 : K)) = r₁.plus.u (d₀ * (1 + (ω : K))) := by
        have harg : d₀ * (ω : K) + d₀ * 1 = d₀ * (1 + (ω : K)) := by ring
        calc (h cu)⁻¹ * r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) *
              (r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) * h cu * r₁.plus.u (d₀ * (ω : K))) *
              r₁.plus.u (d₀ * (1 : K))
            = (h cu)⁻¹ * ((r₁.minus.u (d₀ * (↑(ω⁻¹) : K)) *
              r₁.minus.u (d₀ * (↑(ω⁻¹) : K))) * h cu) *
              (r₁.plus.u (d₀ * (ω : K)) * r₁.plus.u (d₀ * 1)) := by simp only [mul_assoc]
          _ = r₁.plus.u (d₀ * (1 + (ω : K))) := by
              rw [hm_inv, one_mul, inv_mul_cancel, one_mul, ← r₁.plus.add, harg]
      exact hL.symm.trans (h2.trans hR)
    have hmem_plus : r₁.plus.u (d₀ * (1 + (ω : K))) ∈ F.plus := (r₁.positive _).1
    have hmem_minus : r₁.plus.u (d₀ * (1 + (ω : K))) ∈ F.minus := by
      rw [← heq]
      have hT_minus : h cu ∈ F.minus := by
        have hmemT : h cu ∈ F.T.τ.range := ⟨_, rfl⟩
        rw [← F.opposite] at hmemT
        exact hmemT.2
      exact F.minus.mul_mem (F.minus.mul_mem (F.minus.inv_mem hT_minus) (r₁.negative _).1) hT_minus
    have hmem_T : r₁.plus.u (d₀ * (1 + (ω : K))) ∈ F.T.τ.range := by
      rw [← F.opposite]
      exact ⟨hmem_plus, hmem_minus⟩
    obtain ⟨t₀, ht₀⟩ := hmem_T
    obtain ⟨t, ht⟩ := Lattice.separate (K := K) ((d.positive α).mp hα).1
    have hcomm_t : F.T.τ t * r₁.plus.u (d₀ * (1 + (ω : K))) * (F.T.τ t)⁻¹ =
        r₁.plus.u (d₀ * (1 + (ω : K))) := by
      rw [← ht₀, ← map_mul, ← map_inv, ← map_mul, mul_comm t t₀, mul_inv_cancel_right]
    rw [r₁.plus.scales] at hcomm_t
    have htriv_pt : r₁.plus.u (((character α t : K) + 1) * (d₀ * (1 + (ω : K)))) = 1 := by
      have harg : ((character α t : K) + 1) * (d₀ * (1 + (ω : K))) =
          (character α t : K) * (d₀ * (1 + (ω : K))) + d₀ * (1 + (ω : K)) := by ring
      rw [harg, r₁.plus.add, hcomm_t, ← r₁.plus.add, CharTwo.add_self_eq_zero, r₁.plus.zero]
    have hnz1 : (character α t : K) + 1 ≠ 0 := by
      intro h0
      apply ht
      apply Units.ext
      rw [character_zero, Units.val_one]
      have := congrArg (· + 1) h0
      simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
      exact this
    have hnz2 : 1 + (ω : K) ≠ 0 := by
      intro h0
      apply hω_ne1
      have := congrArg (· + 1) h0
      rw [zero_add, add_right_comm, CharTwo.add_self_eq_zero, zero_add] at this
      exact this
    have hnz : ((character α t : K) + 1) * (d₀ * (1 + (ω : K))) ≠ 0 :=
      mul_ne_zero hnz1 (mul_ne_zero hd0_ne hnz2)
    apply r₁.plus_nontrivial hα
    intro y
    by_cases hy : y = 0
    · rw [hy, r₁.plus.zero]
    obtain ⟨z, hz⟩ := square_roots K (y / (((character α t : K) + 1) * (d₀ * (1 + (ω : K)))))
    have hz0 : z ≠ 0 := fun h0 => hy (by
      rw [h0, zero_pow (by decide)] at hz
      exact (div_eq_zero_iff.mp hz.symm).resolve_right hnz)
    let zu : Kˣ := Units.mk0 z hz0
    have hsc := h_scales zu (((character α t : K) + 1) * (d₀ * (1 + (ω : K))))
    rw [htriv_pt, mul_one, mul_inv_cancel] at hsc
    have hval : (zu : K) ^ 2 * (((character α t : K) + 1) * (d₀ * (1 + (ω : K)))) = y := by
      change z ^ 2 * _ = y
      rw [hz, div_mul_cancel₀ _ hnz]
    rw [hval] at hsc
    exact hsc.symm
  have hc1 : c = 1 := by
    apply frobenius_inj K 2
    change c ^ 2 = 1 ^ 2
    rw [one_pow]
    have h1 : c + c⁻¹ = 0 := hd0
    have h2 := congrArg (c * ·) h1
    rw [mul_add, mul_zero, ← sq, mul_inv_cancel₀ hc0] at h2
    have h3 := congrArg (· + 1) h2
    simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h3
    exact h3
  have hcu1 : cu = 1 := Units.ext hc1
  have hg1 : g = 1 := by
    have h1 := hg_eq 1
    rw [hd0, zero_mul, zero_mul, r₁.minus.zero, r₁.plus.zero, hcu1, h_one, one_mul, mul_one] at h1
    exact h1
  have hrn : r₂.n = r₁.n := by
    calc r₂.n = (r₁.n * r₁.n) * r₂.n := by rw [Root.n_sq r₁, one_mul]
      _ = r₁.n * g := by simp only [g, mul_assoc]
      _ = r₁.n := by rw [hg1, mul_one]
  exact ⟨fun t => by rw [hc t, hc1, one_mul], fun t => by rw [hcm t, hc1, one_mul], hrn⟩

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] [IsAlgClosed K] in
private theorem reflection_involutive {a : F.P} (ha : a ∈ d.roots) (x : F.P) :
    d.rootReflection a (d.rootReflection a x) = x := by
  rw [d.reflection_apply, d.reflection_apply, sub_pair, smul_pair, (d.reflection a ha).1]
  have h : Lattice.pair x (d.coroot a) - Lattice.pair x (d.coroot a) * 2 =
      -Lattice.pair x (d.coroot a) := by ring
  rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Conjugating an `n`-compatible root datum `r_β` by `r_α.n` produces the unique `n`-compatible
root datum for `s_α(β)` identically (canonical sign-free char-2 pinning on `R`). -/
theorem Root.n_compatible_conj_eq (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    {n : G.Point K} (hn2 : n * n = 1)
    {α β : F.P} (hα : α ∈ d.roots) (hβ : β ∈ d.roots) (hγ : d.rootReflection α β ∈ d.roots)
    {r_α : d.Root α} {r_β : d.Root β} {r_γ : d.Root (d.rootReflection α β)}
    (hα_comp : Root.NCompatible n r_α) (hβ_comp : Root.NCompatible n r_β)
    (hγ_comp : Root.NCompatible n r_γ) :
    (∀ t, r_α.n * r_β.plus.u t * r_α.n = r_γ.plus.u t) ∧
    (∀ t, r_α.n * r_β.minus.u t * r_α.n = r_γ.minus.u t) ∧
    r_α.n * r_β.n * r_α.n = r_γ.n ∧
    localAd r_α.n r_β.plus.vector = r_γ.plus.vector := by
  let γ := d.rootReflection α β
  have hγs : γ ∈ d.signedRoots := (d.mem_signedRoots γ).mpr (Or.inl hγ)
  have hγns : -γ ∈ d.signedRoots := (d.mem_signedRoots (-γ)).mpr (Or.inr (by rwa [neg_neg]))
  let p_plus : F.Parameter γ :=
    Parameter.conjBy r_β.plus r_α.n (d.rootReflection α) r_α.implements (Root.n_sq r_α) rfl
  let p_minus : F.Parameter (-γ) :=
    Parameter.conjBy r_β.minus r_α.n (d.rootReflection α) r_α.implements (Root.n_sq r_α) (map_neg _ β)
  obtain ⟨c, hc⟩ := Parameter.unique_up_to_scale hsupp hnod hrank hγs p_plus r_γ.plus
    (r_γ.plus_vector hsupp hnod hγ)
  obtain ⟨c', hc'⟩ := Parameter.unique_up_to_scale hsupp hnod hrank hγns p_minus r_γ.minus
    (r_γ.minus_vector hsupp hnod hγ)
  have hrα_comm : n * r_α.n = r_α.n * n := by
    have h := hα_comp.n_comm hn2 hα
    calc n * r_α.n = (n * r_α.n * n) * n := by rw [mul_assoc, hn2, mul_one]
      _ = r_α.n * n := by rw [h]
  have hp_pos : ∀ t, p_plus.u t ∈ F.U := fun t => by rw [hc t]; exact r_γ.positive _
  have hp_neg : ∀ t, p_minus.u t ∈ F.Uminus := fun t => by rw [hc' t]; exact r_γ.negative _
  have hcoroot_conj : ∀ z : Kˣ,
      r_α.n * F.T.τ (cocharacter (d.coroot β) z) * r_α.n =
        F.T.τ (cocharacter (d.coroot γ) z) := by
    intro z
    obtain ⟨u, hu, hch⟩ := r_α.implements (cocharacter (d.coroot β) z)
    rw [r_α.inv] at hu
    rw [hu]
    congr 1
    have hmet_eq : d.metric γ γ = d.metric β β := d.metric_invariant hα β β
    have hβ_pos_met : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβ).1
    have hpair : ∀ a : F.P, character a u = character a (cocharacter (d.coroot γ) z) := by
      intro a
      rw [← hch a, character_pair, character_pair]
      congr 1
      have h1 := d.metric_pair hβ (d.rootReflection α a)
      have h2 := d.metric_pair hγ a
      have h3 : d.metric (d.rootReflection α a) β = d.metric a γ := by
        have hi := d.metric_invariant hα (d.rootReflection α a) β
        rw [reflection_involutive hα] at hi
        exact hi.symm
      rw [h3] at h1
      rw [show (d.rootReflection α) β = γ from rfl, hmet_eq] at h2
      nlinarith
    funext j
    simpa only [character_unit] using hpair (unitVector j)
  let r_conj : d.Root γ :=
    { plus := p_plus
      minus := p_minus
      positive := hp_pos
      negative := hp_neg
      n := r_α.n * r_β.n * r_α.n
      gauss := fun z => by
        change r_α.n * r_β.minus.u z * r_α.n =
          (r_α.n * r_β.plus.u (↑(z⁻¹) : K) * r_α.n) * (r_α.n * r_β.n * r_α.n) *
            F.T.τ (cocharacter (d.coroot γ) z) *
            (r_α.n * r_β.plus.u (↑(z⁻¹) : K) * r_α.n)
        rw [← hcoroot_conj z, r_β.gauss z]
        have hsq := Root.n_sq r_α
        calc r_α.n * (r_β.plus.u ↑z⁻¹ * r_β.n * F.T.τ (cocharacter (d.coroot β) z) *
                r_β.plus.u ↑z⁻¹) * r_α.n
            = r_α.n * r_β.plus.u ↑z⁻¹ * (r_α.n * r_α.n) * r_β.n * (r_α.n * r_α.n) *
                F.T.τ (cocharacter (d.coroot β) z) * (r_α.n * r_α.n) *
                r_β.plus.u ↑z⁻¹ * r_α.n := by
              rw [hsq, mul_one, mul_one, mul_one]; simp only [mul_assoc]
          _ = (r_α.n * r_β.plus.u ↑z⁻¹ * r_α.n) * (r_α.n * r_β.n * r_α.n) *
                (r_α.n * F.T.τ (cocharacter (d.coroot β) z) * r_α.n) *
                (r_α.n * r_β.plus.u ↑z⁻¹ * r_α.n) := by simp only [mul_assoc] }
  have hconj_comp : Root.NCompatible n r_conj := fun t => by
    change n * (r_α.n * r_β.plus.u t * r_α.n) * n = r_α.n * r_β.minus.u t * r_α.n
    calc n * (r_α.n * r_β.plus.u t * r_α.n) * n
        = (n * r_α.n) * r_β.plus.u t * (r_α.n * n) := by simp only [mul_assoc]
      _ = (r_α.n * n) * r_β.plus.u t * (n * r_α.n) := by rw [hrα_comm]
      _ = r_α.n * (n * r_β.plus.u t * n) * r_α.n := by simp only [mul_assoc]
      _ = r_α.n * r_β.minus.u t * r_α.n := by rw [hβ_comp t]
  obtain ⟨hp_eq, hm_eq, hn_eq⟩ :=
    Root.n_compatible_unique hsupp hnod hrank hγ hγ_comp hconj_comp
  refine ⟨hp_eq, hm_eq, hn_eq, ?_⟩
  apply Subtype.ext
  apply Dual.ext
  intro f
  rw [localAd, Hom.tangent_apply, Parameter.vector_apply, Parameter.vector_apply]
  exact congrArg (fun P : K[X] => P.coeff 1) (by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval, ← Point.specializeAt_eval, r_β.plus.path_at, r_γ.plus.path_at]
    change ((conjugate r_α.n⁻¹).point (r_β.plus.u t)).eval f = _
    have hbase : base K r_α.n⁻¹ = r_α.n⁻¹ := by ext u; exact Algebra.algebraMap_self_apply _
    rw [conjugate_point, hbase, inv_inv, r_α.inv]
    exact congrArg (fun g : G.Point K => g.eval f) (hp_eq t))

end ParameterUniqueness
end RankOne

/-! ### Part 2: Classification-free rigidity at `n` (`rigidity_at_n`) and Lemma `lem:rigid` -/

section RigidityAtN

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem metric_add [Infinite K] (x y z : F.P) :
    d.metric (x + y) z = d.metric x z + d.metric y z := by
  simp only [metric, map_add, add_pair, Finset.sum_add_distrib]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem metric_zero [Infinite K] (z : F.P) : d.metric 0 z = 0 := by
  simp only [metric, map_zero, zero_pair, Finset.sum_const_zero]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem metric_add_self [Infinite K] (x y : F.P) :
    d.metric (x + y) (x + y) = d.metric x x + 2 * d.metric x y + d.metric y y := by
  rw [metric_add, d.metric_symm x (x + y), metric_add, d.metric_symm y (x + y), metric_add,
    d.metric_symm y x]
  ring

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem metric_sub_self [Infinite K] (x y : F.P) :
    d.metric (x - y) (x - y) = d.metric x x - 2 * d.metric x y + d.metric y y := by
  rw [d.metric_sub, d.metric_symm x (x - y), d.metric_sub, d.metric_symm y (x - y), d.metric_sub,
    d.metric_symm y x]
  ring

private theorem adSplit_proj_eq (a : F.P) (v : G.lie) :
    d.adSplit.proj a v = d.weightProj a v := rfl

private theorem weightProj_eq_zero_of_not_mem_support (v : G.lie) {a : F.P}
    (ha : a ∉ d.adSplit.support v) : d.weightProj a v = 0 := by
  conv_lhs => rw [← d.adSplit.sum_proj v, map_sum]
  exact Finset.sum_eq_zero fun b hb =>
    d.weightProj_other (fun h => ha (h ▸ hb)) (d.adEig.mp (d.adSplit.weight_proj b v))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem mem_Γ_w0 {x : F.P} (hx : x ∈ d.Γ) : d.w₀ x = -x := by
  rw [d.mem_Γ] at hx
  have h := congrArg Neg.neg hx
  rw [neg_neg] at h
  exact h.symm

omit [IsAlgClosed K] in
theorem lie_rsq_add_ad (x y : G.lie) :
    G.rsq (x + y) = G.rsq x + G.rsq y + G.model.ad x y := by
  apply Subtype.ext
  change (x.val + y.val) * (x.val + y.val) =
    x.val * x.val + y.val * y.val + (G.model.ad x y).val
  rw [G.model_ad, mul_add, add_mul, add_mul]
  abel

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem toral_rsq_eq_zero {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range)
    (hsq : G.rsq v = 0) : v = 0 := by
  apply F.T.dChar_detect hv
  intro a
  apply frobenius_inj K 2
  change (F.T.dChar a v) ^ 2 = 0 ^ 2
  rw [zero_pow (by decide), ← F.T.dChar_sq hv a, hsq, map_zero]

/-- Any `v ∈ G.lie` fixed by the centralizer torus `T₀ = T^n` is supported on `R ∪ {0}`. -/
theorem fixed_by_n_torus_support (hsupp : d.RootSupport) {n : G.Point K}
    (hn2 : n * n = 1) (himp : F.Implements n d.w₀.toLinearMap) {v : G.lie}
    (hfix : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v = v) :
    ∀ γ : F.P, γ ∉ negatedRoots d → γ ≠ 0 → d.weightProj γ v = 0 := by
  intro γ hγ_not hγ0
  by_contra hnz
  have hγ_signed : γ ∈ d.signedRoots :=
    (d.mem_signedRoots γ).mpr (hsupp γ hγ0 _ hnz (d.adEig.mp (d.adSplit.weight_proj γ v)))
  have hnot_neg : d.w₀ γ ≠ -γ := fun h => hγ_not ((mem_negatedRoots d).mpr ⟨hγ_signed, h⟩)
  have hsum_ne : γ + d.w₀ γ ≠ 0 := fun h => hnot_neg (eq_neg_of_add_eq_zero_right h)
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) hsum_ne
  obtain ⟨u, hu, hch⟩ := himp t
  have hni : n⁻¹ = n := inv_eq_of_mul_eq_one_right hn2
  have htu_comm : F.T.τ (t * u) * n * (F.T.τ (t * u))⁻¹ = n := by
    have h1 : F.T.τ t * n = n * F.T.τ u := by
      calc F.T.τ t * n = (n * n) * F.T.τ t * n := by rw [hn2, one_mul]
        _ = n * (n⁻¹ * F.T.τ t * n) := by rw [hni]; simp only [mul_assoc]
        _ = n * F.T.τ u := by rw [hu]
    have h2 : F.T.τ u * n = n * F.T.τ t := by
      calc F.T.τ u * n = (n⁻¹ * F.T.τ t * n) * n := by rw [← hu]
        _ = n * F.T.τ t * (n * n) := by rw [hni]; simp only [mul_assoc]
        _ = n * F.T.τ t := by rw [hn2, mul_one]
    have hcomm : F.T.τ (t * u) * n = n * F.T.τ (t * u) := by
      calc F.T.τ (t * u) * n = F.T.τ t * (F.T.τ u * n) := by rw [map_mul, mul_assoc]
        _ = (F.T.τ t * n) * F.T.τ t := by rw [h2, mul_assoc]
        _ = n * (F.T.τ u * F.T.τ t) := by rw [h1, mul_assoc]
        _ = n * F.T.τ (t * u) := by rw [← map_mul, mul_comm u t]
    rw [hcomm, mul_inv_cancel_right]
  have hfv : localAd (F.T.τ (t * u)) v = v := hfix _ htu_comm
  have hproj : d.weightProj γ (localAd (F.T.τ (t * u)) v) =
      (character γ (t * u) : K) • d.weightProj γ v := by
    conv_lhs => rw [← d.adSplit.sum_proj v, map_sum, map_sum]
    rw [Finset.sum_eq_single γ]
    · have hw := d.adEig.mp (d.adSplit.weight_proj γ v)
      rw [hw (t * u), map_smul, d.weightProj_same hw, adSplit_proj_eq]
    · intro b _ hb
      have hw := d.adEig.mp (d.adSplit.weight_proj b v)
      rw [hw (t * u), map_smul, d.weightProj_other (Ne.symm hb) hw, smul_zero]
    · intro hnot
      have h0 : d.adSplit.proj γ v = 0 := weightProj_eq_zero_of_not_mem_support v hnot
      rw [h0, map_zero, map_zero]
  rw [hfv] at hproj
  have hch_eq : character γ (t * u) = 1 := by
    apply Units.ext
    rw [Units.val_one]
    have hsc := smul_left_injective K hnz (hproj.symm.trans (one_smul K _).symm)
    exact hsc
  rw [character_mul, ← hch γ, ← character_add] at hch_eq
  exact ht (hch_eq.trans (character_zero t).symm)

/-- For `v` fixed by `J_n`, the support of `v` in `R` is closed under all reflections `s_α`
(`α ∈ R⁺`). -/
theorem fixed_by_J_n_weight_orbits (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    (p : d.RootGroups) {n : G.Point K} (hn2 : n * n = 1)
    (himp : F.Implements n d.w₀.toLinearMap) {v : G.lie}
    (hfix : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v = v)
    {α : F.P} (hα : α ∈ d.roots) (hα_neg : d.w₀ α = -α)
    {γ : F.P} (hγ0 : d.weightProj γ v = 0) :
    d.weightProj (d.rootReflection α γ) v = 0 := by
  obtain ⟨r', hr'⟩ := Root.exists_n_compatible hsupp hnod hrank hn2 himp hα hα_neg (p.root α hα)
  have hcomm : r'.n * n * (r'.n)⁻¹ = n := by
    rw [r'.inv]
    have h1 := hr'.n_comm hn2 hα
    calc r'.n * n * r'.n = r'.n * (n * r'.n * n) * n := by
          simp only [mul_assoc, hn2, mul_one]
      _ = r'.n * r'.n * n := by rw [h1]
      _ = n := by rw [Root.n_sq r', one_mul]
  have hfv : localAd r'.n v = v := hfix r'.n hcomm
  rw [← hfv]
  conv_lhs => rw [← d.adSplit.sum_proj v, map_sum, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hw := r'.implements.adjoint (d.adEig.mp (d.adSplit.weight_proj b v))
  by_cases hb : b = γ
  · subst hb
    rw [adSplit_proj_eq, hγ0, map_zero, map_zero]
  · refine d.weightProj_other ?_ hw
    intro heq
    apply hb
    have h2 := congrArg (d.rootReflection α) heq
    rw [reflection_involutive hα, reflection_involutive hα] at h2
    exact h2.symm

/-- Weight-shift support lemma for an ordered product of positive cascade root elements
`∏_{i ∈ l} x_i(1)`: if no strictly positive `ℕ`-combination of roots in `l` shifts a nonzero
weight component of `v` onto `γ`, then the `γ`-weight projection is unchanged. -/
theorem list_upperProd_weightProj_eq (p : d.RootGroups) (l : List d.cascade) (v : G.lie) :
    ∀ γ : F.P,
      (∀ (μ : F.P) (k : d.cascade → ℕ),
        (∀ i, i ∉ l → k i = 0) → (∃ i ∈ l, 0 < k i) →
        μ + ∑ i : d.cascade, (k i : ℤ) • i.val = γ → d.weightProj μ v = 0) →
      d.weightProj γ (localAd (l.map fun i => (p.member i).plus.u 1).prod v) = d.weightProj γ v := by
  induction l with
  | nil =>
    intro γ _
    simp [localAd_one]
  | cons a l ih =>
    intro γ hno
    simp only [List.map_cons, List.prod_cons, localAd_mul]
    set w := localAd (l.map fun i => (p.member i).plus.u 1).prod v
    obtain ⟨N, hN, hexp⟩ := (p.member a).plus.expansion w
    rw [hexp, map_sum]
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem 0 h0_mem]
    · rw [pow_zero, one_smul, Parameter.term_zero]
      apply ih γ
      intro μ k hk_supp ⟨j, hj_l, hj_pos⟩ hsum
      exact hno μ k (fun i hi => hk_supp i (fun h => hi (List.mem_cons_of_mem a h)))
        ⟨j, List.mem_cons_of_mem a hj_l, hj_pos⟩ hsum
    · intro m _ hm0
      rw [one_pow, one_smul]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hterm_proj : d.weightProj γ ((p.member a).plus.term w m) =
          (p.member a).plus.term (d.weightProj (γ - (m : ℤ) • a.val) w) m := by
        have hdecomp := d.adSplit.sum_proj w
        have hlin : ∀ u₁ u₂ : G.lie, (p.member a).plus.term (u₁ + u₂) m =
            (p.member a).plus.term u₁ m + (p.member a).plus.term u₂ m := fun u₁ u₂ => by
          apply Subtype.ext; apply Dual.ext; intro f
          rw [Parameter.term_apply]
          change _ = ((p.member a).plus.term u₁ m).val.lin f + ((p.member a).plus.term u₂ m).val.lin f
          rw [Parameter.term_apply, Parameter.term_apply, ← Polynomial.coeff_add]
          exact congrArg (fun P : K[X] => P.coeff m) (by
            apply Polynomial.funext; intro t
            rw [eval_add, Parameter.series_eval, Parameter.series_eval, Parameter.series_eval, map_add]
            rfl)
        have hlin0 : (p.member a).plus.term 0 m = 0 := by
          apply Subtype.ext; apply Dual.ext; intro f
          rw [Parameter.term_apply]
          have hpoly : (p.member a).plus.series 0 f = 0 := by
            apply Polynomial.funext; intro t
            rw [Parameter.series_eval, map_zero, eval_zero]; rfl
          rw [hpoly, Polynomial.coeff_zero]; rfl
        have hsum_term : ∀ (S : Finset F.P) (f : F.P → G.lie),
            (p.member a).plus.term (∑ b ∈ S, f b) m = ∑ b ∈ S, (p.member a).plus.term (f b) m := by
          classical
          intro S f
          induction S using Finset.induction_on with
          | empty => simp [hlin0]
          | insert x S hx ihS => simp [Finset.sum_insert hx, hlin, ihS]
        conv_lhs => rw [← hdecomp, hsum_term, map_sum]
        by_cases hmem : γ - (m : ℤ) • a.val ∈ (d.adSplit.support w)
        · rw [Finset.sum_eq_single (γ - (m : ℤ) • a.val)]
          · have hw' := (p.member a).plus.term_weight
              (d.adEig.mp (d.adSplit.weight_proj (γ - (m : ℤ) • a.val) w)) m
            rw [sub_add_cancel] at hw'
            rw [d.weightProj_same hw', adSplit_proj_eq]
          · intro b _ hb
            have hw' := (p.member a).plus.term_weight (d.adEig.mp (d.adSplit.weight_proj b w)) m
            refine d.weightProj_other ?_ hw'
            intro heq
            exact hb (eq_sub_of_add_eq heq.symm)
          · intro hnot; exact (hnot hmem).elim
        · rw [weightProj_eq_zero_of_not_mem_support w hmem, hlin0]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hw' := (p.member a).plus.term_weight (d.adEig.mp (d.adSplit.weight_proj b w)) m
          refine d.weightProj_other ?_ hw'
          intro heq
          exact hmem ((eq_sub_of_add_eq heq.symm) ▸ hb)
      rw [hterm_proj]
      have hw_zero : d.weightProj (γ - (m : ℤ) • a.val) w = 0 := by
        have hstep : d.weightProj (γ - (m : ℤ) • a.val) w =
            d.weightProj (γ - (m : ℤ) • a.val) v := by
          apply ih (γ - (m : ℤ) • a.val)
          intro μ k hk_supp _ hsum
          let k' : d.cascade → ℕ := fun i => if i = a then k i + m else k i
          refine hno μ k' ?_ ⟨a, List.mem_cons_self .., by dsimp only [k']; rw [ite_eq_left rfl]; omega⟩ ?_
          · intro i hi
            have hia : i ≠ a := fun h => hi (by subst h; exact List.mem_cons_self)
            have hil : i ∉ l := fun h => hi (List.mem_cons_of_mem a h)
            dsimp only [k']; rw [ite_eq_right hia]; exact hk_supp i hil
          · have hsplit : ∑ i : d.cascade, (k' i : ℤ) • i.val =
                (m : ℤ) • a.val + ∑ i : d.cascade, (k i : ℤ) • i.val := by
              classical
              have hfun : ∀ i : d.cascade, (k' i : ℤ) • i.val =
                  (if i = a then (m : ℤ) • a.val else 0) + (k i : ℤ) • i.val := by
                intro i
                by_cases hi : i = a
                · subst hi; dsimp only [k']; rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_add, add_smul, add_comm]
                · dsimp only [k']; rw [ite_eq_right hi, ite_eq_right hi, zero_add]
              simp_rw [hfun]
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a,
                ite_eq_left (Finset.mem_univ a)]
            rw [hsplit, ← add_assoc, add_comm μ, add_assoc, hsum, add_sub_cancel]
        rw [hstep]
        let k0 : d.cascade → ℕ := fun i => if i = a then m else 0
        refine hno (γ - (m : ℤ) • a.val) k0 ?_
          ⟨a, List.mem_cons_self .., by dsimp only [k0]; rw [ite_eq_left rfl]; exact hm_pos⟩ ?_
        · intro i hi
          dsimp only [k0]
          rw [ite_eq_right (fun h => hi (by subst h; exact List.mem_cons_self))]
        · have hsum0 : ∑ i : d.cascade, (k0 i : ℤ) • i.val = (m : ℤ) • a.val := by
            classical
            have hfun : ∀ i : d.cascade, (k0 i : ℤ) • i.val =
                if i = a then (m : ℤ) • a.val else 0 := by
              intro i
              by_cases hi : i = a
              · subst hi; dsimp only [k0]; rw [ite_eq_left rfl, ite_eq_left rfl]
              · dsimp only [k0]; rw [ite_eq_right hi, ite_eq_right hi, Nat.cast_zero, zero_smul]
            simp_rw [hfun]
            rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
          rw [hsum0, sub_add_cancel]
      rw [hw_zero]
      apply Subtype.ext; apply Dual.ext; intro f
      rw [Parameter.term_apply]
      have hpoly : (p.member a).plus.series 0 f = 0 := by
        apply Polynomial.funext; intro t
        rw [Parameter.series_eval, map_zero, eval_zero]; rfl
      rw [hpoly, Polynomial.coeff_zero]; rfl

/-- On any `v` supported on `R ∪ {0}`, `Ad(u)` leaves the weight-`(-β)` projection unchanged
for every cascade root `β ∈ d.cascade`. -/
theorem upperProduct_preserves_neg_cascade_proj (hsupp : d.RootSupport) (hnod : d.NoDouble)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (p : d.RootGroups) {v : G.lie}
    (hv_supp : ∀ γ, γ ∉ negatedRoots d → γ ≠ 0 → d.weightProj γ v = 0)
    {β : F.P} (hβ : β ∈ d.cascade) :
    d.weightProj (-β) (localAd (p.upperProduct 1) v) = d.weightProj (-β) v := by
  apply list_upperProd_weightProj_eq p d.order v (-β)
  intro μ k _ ⟨i, _, hi_pos⟩ hsum
  have hβ_root : β ∈ d.roots := d.recursion.subset hβ
  have hk_sum_pos : 1 ≤ ∑ j : d.cascade, (k j : ℤ) := by
    have hle : (k i : ℤ) ≤ ∑ j : d.cascade, (k j : ℤ) :=
      Finset.single_le_sum (f := fun j : d.cascade => (k j : ℤ))
        (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
    omega
  have hdeg_sum : d.degree (∑ j : d.cascade, (k j : ℤ) • j.val) = 2 * ∑ j : d.cascade, (k j : ℤ) := by
    rw [Data.degree, sum_pair]
    calc ∑ j : d.cascade, Lattice.pair ((k j : ℤ) • j.val) d.η
        = ∑ j : d.cascade, (k j : ℤ) * 2 := Finset.sum_congr rfl fun j _ => by
          rw [smul_pair, show Lattice.pair j.val d.η = d.degree j.val from rfl,
            hex.degree_root hw j.val j.property]
      _ = 2 * ∑ j : d.cascade, (k j : ℤ) := by rw [← Finset.sum_mul, mul_comm]
  have hdeg_β : d.degree (-β) = -2 := by
    rw [Data.degree, neg_pair, show Lattice.pair β d.η = d.degree β from rfl,
      hex.degree_root hw β hβ]
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [zero_add] at hsum
    have hht := congrArg d.height hsum
    rw [height, sum_pair, height, neg_pair] at hht
    have hpos_L : 0 < ∑ j : d.cascade, Lattice.pair ((k j : ℤ) • j.val) d.twiceRho := by
      have hterm : ∀ j : d.cascade, 0 ≤ Lattice.pair ((k j : ℤ) • j.val) d.twiceRho := fun j => by
        rw [smul_pair]
        exact mul_nonneg (Int.natCast_nonneg _) (hsupp.positive j.val (d.recursion.subset j.property)).le
      have hi_gt : 0 < Lattice.pair ((k i : ℤ) • i.val) d.twiceRho := by
        rw [smul_pair]
        exact mul_pos (by omega) (hsupp.positive i.val (d.recursion.subset i.property))
      exact lt_of_lt_of_le hi_gt (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i))
    have hpos_R : 0 < Lattice.pair β d.twiceRho := hsupp.positive β hβ_root
    omega
  · by_cases hμR : μ ∈ negatedRoots d
    · have hdeg_μ : d.degree μ = -2 - 2 * ∑ j : d.cascade, (k j : ℤ) := by
        have hd := congrArg d.degree hsum
        rw [d.degree_add, hdeg_sum, hdeg_β] at hd
        omega
      have hbd := (negatedRoots_degree_bounds d hex hμR).1
      have hk1 : ∑ j : d.cascade, (k j : ℤ) = 1 := by omega
      have hki1 : k i = 1 := by
        have hle : (k i : ℤ) ≤ ∑ j : d.cascade, (k j : ℤ) :=
          Finset.single_le_sum (f := fun j : d.cascade => (k j : ℤ))
            (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
        omega
      have hk_other : ∀ j : d.cascade, j ≠ i → k j = 0 := by
        intro j hji
        by_contra hj0
        have hpair : (k i : ℤ) + (k j : ℤ) ≤ ∑ x : d.cascade, (k x : ℤ) := by
          have hsub : ({i, j} : Finset d.cascade) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => Int.natCast_nonneg (k x))
          rwa [Finset.sum_pair hji.symm] at hs
        omega
      have hsum_single : ∑ j : d.cascade, (k j : ℤ) • j.val = i.val := by
        rw [Finset.sum_eq_single i]
        · rw [hki1, Nat.cast_one, one_smul]
        · intro j _ hji; rw [hk_other j hji, Nat.cast_zero, zero_smul]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [hsum_single] at hsum
      have hμ_eq : μ = -β - i.val := eq_sub_of_add_eq hsum
      by_cases hbi : i.val = β
      · rw [hbi] at hμ_eq
        have hμ_neg : -μ = β + β := by rw [hμ_eq]; abel
        have hμs := ((mem_negatedRoots d).mp hμR).1
        rcases (d.mem_signedRoots μ).mp hμs with hpos | hneg
        · have hht := hsupp.positive μ hpos
          have hht2 : d.height μ = -2 * d.height β := by
            rw [show μ = -(β + β) by rw [← hμ_neg, neg_neg], height, neg_pair, add_pair, height]; ring
          have := hsupp.positive β hβ_root; omega
        · rw [hμ_neg] at hneg
          exact (hnod β hβ_root hneg).elim
      · have hμ_lin : μ = (-1 : ℤ) • β + (-1 : ℤ) • i.val := by
          rw [hμ_eq]; simp [sub_eq_add_neg]
        have hμ_w : F.T.Weight ((-1 : ℤ) • β + (-1 : ℤ) • i.val) (d.weightProj μ v) :=
          hμ_lin ▸ d.adEig.mp (d.adSplit.weight_proj μ v)
        exact hsupp.no_mix hβ i.property (Ne.symm hbi) (show (-1 : ℤ) ≠ 0 by decide)
          (show (-1 : ℤ) ≠ 0 by decide) hμ_w
    · exact hv_supp μ hμR hμ0

/-- On any `v` supported on `R ∪ {0}`, if `γ ∈ R⁺` has `d.degree γ = 2` and `γ + β ∉ d.roots`
for all `β ∈ d.cascade`, then `Ad(u)` leaves the weight-`(-γ)` projection unchanged. -/
theorem upperProduct_preserves_short_deg2_proj (hsupp : d.RootSupport)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (p : d.RootGroups) {v : G.lie}
    (hv_supp : ∀ μ, μ ∉ negatedRoots d → μ ≠ 0 → d.weightProj μ v = 0)
    {γ : F.P} (hγ_root : γ ∈ d.roots) (hγ_deg : d.degree γ = 2)
    (hno_sum : ∀ β ∈ d.cascade, γ + β ∉ d.roots) :
    d.weightProj (-γ) (localAd (p.upperProduct 1) v) = d.weightProj (-γ) v := by
  apply list_upperProd_weightProj_eq p d.order v (-γ)
  intro μ k _ ⟨i, _, hi_pos⟩ hsum
  have hk_sum_pos : 1 ≤ ∑ j : d.cascade, (k j : ℤ) := by
    have hle : (k i : ℤ) ≤ ∑ j : d.cascade, (k j : ℤ) :=
      Finset.single_le_sum (f := fun j : d.cascade => (k j : ℤ))
        (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
    omega
  have hdeg_sum : d.degree (∑ j : d.cascade, (k j : ℤ) • j.val) = 2 * ∑ j : d.cascade, (k j : ℤ) := by
    rw [Data.degree, sum_pair]
    calc ∑ j : d.cascade, Lattice.pair ((k j : ℤ) • j.val) d.η
        = ∑ j : d.cascade, (k j : ℤ) * 2 := Finset.sum_congr rfl fun j _ => by
          rw [smul_pair, show Lattice.pair j.val d.η = d.degree j.val from rfl,
            hex.degree_root hw j.val j.property]
      _ = 2 * ∑ j : d.cascade, (k j : ℤ) := by rw [← Finset.sum_mul, mul_comm]
  have hdeg_neg : d.degree (-γ) = -2 := by
    rw [Data.degree, neg_pair, show Lattice.pair γ d.η = d.degree γ from rfl, hγ_deg]
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [zero_add] at hsum
    have hht := congrArg d.height hsum
    rw [height, sum_pair, height, neg_pair] at hht
    have hpos_L : 0 < ∑ j : d.cascade, Lattice.pair ((k j : ℤ) • j.val) d.twiceRho := by
      have hterm : ∀ j : d.cascade, 0 ≤ Lattice.pair ((k j : ℤ) • j.val) d.twiceRho := fun j => by
        rw [smul_pair]
        exact mul_nonneg (Int.natCast_nonneg _) (hsupp.positive j.val (d.recursion.subset j.property)).le
      have hi_gt : 0 < Lattice.pair ((k i : ℤ) • i.val) d.twiceRho := by
        rw [smul_pair]
        exact mul_pos (by omega) (hsupp.positive i.val (d.recursion.subset i.property))
      exact lt_of_lt_of_le hi_gt (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i))
    have hpos_R : 0 < Lattice.pair γ d.twiceRho := hsupp.positive γ hγ_root
    omega
  · by_cases hμR : μ ∈ negatedRoots d
    · have hdeg_μ : d.degree μ = -2 - 2 * ∑ j : d.cascade, (k j : ℤ) := by
        have hd := congrArg d.degree hsum
        rw [d.degree_add, hdeg_sum, hdeg_neg] at hd
        omega
      have hbd := (negatedRoots_degree_bounds d hex hμR).1
      have hk1 : ∑ j : d.cascade, (k j : ℤ) = 1 := by omega
      have hki1 : k i = 1 := by
        have hle : (k i : ℤ) ≤ ∑ j : d.cascade, (k j : ℤ) :=
          Finset.single_le_sum (f := fun j : d.cascade => (k j : ℤ))
            (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
        omega
      have hk_other : ∀ j : d.cascade, j ≠ i → k j = 0 := by
        intro j hji
        by_contra hj0
        have hpair : (k i : ℤ) + (k j : ℤ) ≤ ∑ x : d.cascade, (k x : ℤ) := by
          have hsub : ({i, j} : Finset d.cascade) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => Int.natCast_nonneg (k x))
          rwa [Finset.sum_pair hji.symm] at hs
        omega
      have hsum_single : ∑ j : d.cascade, (k j : ℤ) • j.val = i.val := by
        rw [Finset.sum_eq_single i]
        · rw [hki1, Nat.cast_one, one_smul]
        · intro j _ hji; rw [hk_other j hji, Nat.cast_zero, zero_smul]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [hsum_single] at hsum
      have hμ_eq : -μ = γ + i.val := by
        have := eq_sub_of_add_eq hsum
        rw [this]; abel
      have hμ_wneg4 : μ ∈ weightNeg4 d := by
        rw [mem_weightNeg4]
        have h1 := (mem_negatedRoots d).mp hμR
        exact ⟨h1.1, h1.2, by omega⟩
      have hneg_root : -μ ∈ d.roots := weightNeg4_neg_mem_roots d hex hsupp.positive hμ_wneg4
      rw [hμ_eq] at hneg_root
      exact (hno_sum i.val i.property hneg_root).elim
    · exact hv_supp μ hμR hμ0

/-- On any weight-`0` (toral) vector `v`, `Ad(u) v` has zero weight projection in every negative
`η`-degree. -/
theorem upperProduct_toral_nonneg_degree (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (p : d.RootGroups) {v : G.lie} (hv0 : F.T.Weight 0 v) {γ : F.P} (hγ : d.degree γ < 0) :
    d.weightProj γ (localAd (p.upperProduct 1) v) = 0 := by
  have hγ0 : γ ≠ 0 := fun h => by rw [h, d.degree_zero] at hγ; omega
  have heq : d.weightProj γ (localAd (p.upperProduct 1) v) = d.weightProj γ v := by
    apply list_upperProd_weightProj_eq p d.order v γ
    intro μ k _ _ hsum
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [zero_add] at hsum
      have hd := congrArg d.degree hsum
      rw [Data.degree, sum_pair] at hd
      have hnn : 0 ≤ ∑ j : d.cascade, Lattice.pair ((k j : ℤ) • j.val) d.η :=
        Finset.sum_nonneg fun j _ => by
          rw [smul_pair, show Lattice.pair j.val d.η = d.degree j.val from rfl,
            hex.degree_root hw j.val j.property]
          omega
      omega
    · exact d.weightProj_other hμ0 hv0
  rw [heq, d.weightProj_other hγ0 hv0]

/-- Helper: reflecting `γ ∈ R` by cascade roots with negative pairing produces a `W(R)`-conjugate
`γ' ∈ R` with `0 ≤ ⟨γ', β^∨⟩` for all `β ∈ d.cascade`. -/
private theorem cascade_reflect_to_nonneg (hsupp : d.RootSupport) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest) (p : d.RootGroups)
    {n : G.Point K} (hn2 : n * n = 1) (himp : F.Implements n d.w₀.toLinearMap) {v : G.lie}
    (hfix : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v = v)
    {γ : F.P} (hγ : γ ∈ negatedRoots d) :
    ∃ γ' ∈ negatedRoots d, (∀ β ∈ d.cascade, 0 ≤ Lattice.pair γ' (d.coroot β)) ∧
      (d.weightProj γ' v = 0 → d.weightProj γ v = 0) := by
  classical
  have aux : ∀ (S : Finset F.P), S ⊆ d.cascade → ∀ γ ∈ negatedRoots d,
      ∃ γ' ∈ negatedRoots d,
        (∀ β ∈ S, 0 ≤ Lattice.pair γ' (d.coroot β)) ∧
        (∀ β ∈ d.cascade \ S, Lattice.pair γ' (d.coroot β) = Lattice.pair γ (d.coroot β)) ∧
        (d.weightProj γ' v = 0 → d.weightProj γ v = 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ γ hγ
      exact ⟨γ, hγ, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ => rfl, id⟩
    | @insert a S ha ih =>
      intro hsub γ hγ
      have ha_c : a ∈ d.cascade := hsub (Finset.mem_insert_self a S)
      have ha_r : a ∈ d.roots := d.recursion.subset ha_c
      have hS_sub : S ⊆ d.cascade := (Finset.subset_insert a S).trans hsub
      obtain ⟨γ₁, hγ₁R, hγ₁S, hγ₁rest, hγ₁imp⟩ := ih hS_sub γ hγ
      by_cases hpos : 0 ≤ Lattice.pair γ₁ (d.coroot a)
      · refine ⟨γ₁, hγ₁R, ?_, ?_, hγ₁imp⟩
        · intro β hβ
          rcases Finset.mem_insert.mp hβ with rfl | hβS
          · exact hpos
          · exact hγ₁S β hβS
        · intro β hβ
          have hβ' : β ∈ d.cascade \ S := by
            rw [Finset.mem_sdiff] at hβ ⊢
            exact ⟨hβ.1, fun h => hβ.2 (Finset.mem_insert_of_mem h)⟩
          exact hγ₁rest β hβ'
      · let γ₂ := d.rootReflection a γ₁
        have hγ₂s : γ₂ ∈ d.signedRoots := hsupp.signed.reflect ha_r ((mem_negatedRoots d).mp hγ₁R).1
        have ha_neg : d.w₀ a = -a := mem_Γ_w0 (hex.root_gamma hw a ha_c)
        have hγ₂w : d.w₀ γ₂ = -γ₂ := by
          have h1 : d.w₀ γ₁ = -γ₁ := ((mem_negatedRoots d).mp hγ₁R).2
          have h2 : γ₂ = γ₁ - Lattice.pair γ₁ (d.coroot a) • a := d.reflection_apply a γ₁
          rw [h2, map_sub, map_smul, h1, ha_neg, smul_neg]
          abel
        have hγ₂R : γ₂ ∈ negatedRoots d := (mem_negatedRoots d).mpr ⟨hγ₂s, hγ₂w⟩
        have hpair_a : Lattice.pair γ₂ (d.coroot a) = -Lattice.pair γ₁ (d.coroot a) := by
          dsimp only [γ₂]
          rw [d.reflection_apply, sub_pair, smul_pair, (d.reflection a ha_r).1]; ring
        have hpair_other : ∀ β ∈ d.cascade, β ≠ a →
            Lattice.pair γ₂ (d.coroot β) = Lattice.pair γ₁ (d.coroot β) := by
          intro β hβ hβa
          dsimp only [γ₂]
          rw [d.reflection_apply, sub_pair, smul_pair, hex.orthogonal hw ha_c hβ hβa.symm,
            mul_zero, sub_zero]
        refine ⟨γ₂, hγ₂R, ?_, ?_, fun h0 => ?_⟩
        · intro β hβ
          rcases Finset.mem_insert.mp hβ with rfl | hβS
          · omega
          · rw [hpair_other β (hS_sub hβS) (fun h => ha (h ▸ hβS))]
            exact hγ₁S β hβS
        · intro β hβ
          rw [Finset.mem_sdiff] at hβ
          have hβa : β ≠ a := fun h => hβ.2 (h ▸ Finset.mem_insert_self a S)
          have hβS : β ∈ d.cascade \ S :=
            Finset.mem_sdiff.mpr ⟨hβ.1, fun h => hβ.2 (Finset.mem_insert_of_mem h)⟩
          rw [hpair_other β hβ.1 hβa, hγ₁rest β hβS]
        · apply hγ₁imp
          have hinv := fixed_by_J_n_weight_orbits hsupp hnod hrank p hn2 himp hfix ha_r ha_neg h0
          rwa [reflection_involutive ha_r] at hinv
  obtain ⟨γ', hγ'R, hγ'nn, _, hγ'imp⟩ := aux d.cascade (Finset.Subset.refl _) γ hγ
  exact ⟨γ', hγ'R, hγ'nn, hγ'imp⟩

/-- Classification-free vanishing of ALL root components in `R` for any `J_n`-fixed `v ∈ G.lie`
whose `Ad(u)` image has zero `η`-weight `-2` projection. -/
theorem classification_free_root_vanishing (red : G.Reductive)
    (hsupp : d.RootSupport) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest) (p : d.RootGroups)
    {n : G.Point K} (hn2 : n * n = 1) (himp : F.Implements n d.w₀.toLinearMap) {v : G.lie}
    (hfix : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v = v)
    (hneg2 : ∀ γ ∈ negatedRoots d, d.degree γ = -2 →
      d.weightProj γ (localAd (p.upperProduct 1) v) = 0) :
    ∀ γ ∈ negatedRoots d, d.weightProj γ v = 0 := by
  have hv_supp : ∀ γ, γ ∉ negatedRoots d → γ ≠ 0 → d.weightProj γ v = 0 :=
    fixed_by_n_torus_support hsupp hn2 himp hfix
  have hneg_cascade : ∀ β ∈ d.cascade, d.weightProj (-β) v = 0 := by
    intro β hβ
    rw [← upperProduct_preserves_neg_cascade_proj hsupp hnod hex hw p hv_supp hβ]
    have hβ_neg : d.w₀ β = -β := mem_Γ_w0 (hex.root_gamma hw β hβ)
    have hnegR : -β ∈ negatedRoots d :=
      (mem_negatedRoots d).mpr ⟨(d.mem_signedRoots (-β)).mpr (Or.inr (by rw [neg_neg]; exact d.recursion.subset hβ)),
        by rw [map_neg, hβ_neg]⟩
    have hdeg : d.degree (-β) = -2 := by
      rw [Data.degree, neg_pair, show Lattice.pair β d.η = d.degree β from rfl,
        hex.degree_root hw β hβ]
    exact hneg2 (-β) hnegR hdeg
  have hpos_cascade : ∀ β ∈ d.cascade, d.weightProj β v = 0 := by
    intro β hβ
    have hβ_r : β ∈ d.roots := d.recursion.subset hβ
    have hβ_neg : d.w₀ β = -β := mem_Γ_w0 (hex.root_gamma hw β hβ)
    have h := fixed_by_J_n_weight_orbits hsupp hnod hrank p hn2 himp hfix hβ_r hβ_neg
      (hneg_cascade β hβ)
    rwa [map_neg, d.reflection_neg β hβ_r, neg_neg] at h
  -- Helper: if `γ' ∈ R` and `β ∈ d.cascade` satisfy `⟨γ', β^∨⟩ = 1` and `⟨β, γ'^∨⟩ = 1`,
  -- then `γ' - β ∈ R` and `s_{γ' - β}(γ') = β`, so `d.weightProj γ' v = 0`.
  have hconj_to_cascade : ∀ {γ' β : F.P}, γ' ∈ negatedRoots d → β ∈ d.cascade →
      Lattice.pair γ' (d.coroot β) = 1 → Lattice.pair β (signedCoroot d γ') = 1 →
      d.weightProj γ' v = 0 := by
    intro γ' β hγ'R hβ hm hn
    have hβ_r : β ∈ d.roots := d.recursion.subset hβ
    have hγ's : γ' ∈ d.signedRoots := ((mem_negatedRoots d).mp hγ'R).1
    have hγ'w : d.w₀ γ' = -γ' := ((mem_negatedRoots d).mp hγ'R).2
    have hβw : d.w₀ β = -β := mem_Γ_w0 (hex.root_gamma hw β hβ)
    have hdiff_eq : d.rootReflection β γ' = γ' - β := by
      rw [d.reflection_apply, hm, one_smul]
    have hdiff_s : γ' - β ∈ d.signedRoots := hdiff_eq ▸ hsupp.signed.reflect hβ_r hγ's
    have hdiff_w : d.w₀ (γ' - β) = -(γ' - β) := by rw [map_sub, hγ'w, hβw]; abel
    have hmet_eq : d.metric γ' γ' = d.metric β β := by
      have h1 : 1 * d.metric β β = 2 * d.metric γ' β := by
        simpa only [hm] using d.metric_pair hβ_r γ'
      have h2 : 1 * d.metric γ' γ' = 2 * d.metric β γ' := by
        simpa only [hn] using signedCoroot_metric_pair d hγ's β
      rw [d.metric_symm β γ'] at h2; omega
    have hmet_diff : d.metric (γ' - β) (γ' - β) = d.metric β β := by
      have h1 : 2 * d.metric γ' β = d.metric β β := by
        simpa only [hm, one_mul] using (d.metric_pair hβ_r γ').symm
      rw [metric_sub_self, hmet_eq]
      omega
    have hmet_pair : 2 * d.metric γ' (γ' - β) = d.metric β β := by
      have h1 : 2 * d.metric γ' β = d.metric β β := by
        simpa only [hm, one_mul] using (d.metric_pair hβ_r γ').symm
      rw [d.metric_symm γ' (γ' - β), d.metric_sub, d.metric_symm β γ', hmet_eq]
      omega
    have hβ_pos_met : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβ_r).1
    rcases (d.mem_signedRoots (γ' - β)).mp hdiff_s with hpos | hneg
    · have hp1 : Lattice.pair γ' (d.coroot (γ' - β)) = 1 := by
        have h := d.metric_pair hpos γ'
        rw [hmet_diff, hmet_pair] at h
        nlinarith
      have hs : d.rootReflection (γ' - β) γ' = β := by
        rw [d.reflection_apply, hp1, one_smul, sub_sub_cancel]
      have h0 := fixed_by_J_n_weight_orbits hsupp hnod hrank p hn2 himp hfix hpos hdiff_w
        (hpos_cascade β hβ)
      have hs' : d.rootReflection (γ' - β) β = γ' := by
        nth_rw 2 [← hs]
        exact reflection_involutive hpos γ'
      rwa [hs'] at h0
    · have hneg_w : d.w₀ (-(γ' - β)) = -(-(γ' - β)) := by rw [map_neg, hdiff_w]
      have hmet_neg : d.metric (-(γ' - β)) (-(γ' - β)) = d.metric β β := by
        rw [d.metric_neg, d.metric_symm, d.metric_neg, neg_neg, hmet_diff]
      have hp1 : Lattice.pair γ' (d.coroot (-(γ' - β))) = -1 := by
        have h := d.metric_pair hneg γ'
        rw [hmet_neg, d.metric_symm γ' (-(γ' - β)), d.metric_neg, d.metric_symm (γ' - β) γ'] at h
        nlinarith
      have hs : d.rootReflection (-(γ' - β)) γ' = β := by
        rw [d.reflection_apply, hp1, neg_one_smul, sub_neg_eq_add, neg_sub, add_sub_cancel]
      have h0 := fixed_by_J_n_weight_orbits hsupp hnod hrank p hn2 himp hfix hneg hneg_w
        (hpos_cascade β hβ)
      have hs' : d.rootReflection (-(γ' - β)) β = γ' := by
        nth_rw 2 [← hs]
        exact reflection_involutive hneg γ'
      rwa [hs'] at h0
  -- Main proof for arbitrary γ ∈ R
  intro γ hγ
  obtain ⟨γ', hγ'R, hγ'nn, hγ'imp⟩ :=
    cascade_reflect_to_nonneg hsupp hnod hrank hex hw p hn2 himp hfix hγ
  apply hγ'imp
  have hγ's : γ' ∈ d.signedRoots := ((mem_negatedRoots d).mp hγ'R).1
  have hγ'w : d.w₀ γ' = -γ' := ((mem_negatedRoots d).mp hγ'R).2
  have hγ'Γ : γ' ∈ d.Γ := ((mem_negatedRoots_iff_mem_Γ d).mp hγ'R).2
  have hnorm : ∑ β ∈ d.cascade,
      Lattice.pair γ' (d.coroot β) * Lattice.pair β (signedCoroot d γ') = 4 :=
    negatedRoots_norm_sum d hex hγ'R
  have hdeg_eq : d.degree γ' = ∑ β ∈ d.cascade, Lattice.pair γ' (d.coroot β) :=
    d.degree_sum γ'
  have hdeg_nn : 0 ≤ d.degree γ' := by
    rw [hdeg_eq]; exact Finset.sum_nonneg fun β hβ => hγ'nn β hβ
  have hdeg_pos : 0 < d.degree γ' := by
    by_contra hle
    have h0 : d.degree γ' = 0 := by omega
    rw [hdeg_eq] at h0
    have hall0 : ∀ β ∈ d.cascade, Lattice.pair γ' (d.coroot β) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => hγ'nn β hβ)).mp h0
    have htw := hex.twice hγ'Γ
    rw [Finset.sum_eq_zero (fun β hβ => by rw [hall0 β hβ, zero_smul])] at htw
    have hγ'0 : γ' = 0 := by
      have hmet := congrArg (fun x => d.metric x x) htw
      have h2 : d.metric (γ' + γ') (γ' + γ') = 4 * d.metric γ' γ' := by
        rw [metric_add_self]; ring
      rw [h2, metric_zero] at hmet
      have hpos := signedCoroot_metric_pos d hγ's
      omega
    exact d.signedRoot_ne ⟨γ', hγ's⟩ hγ'0
  have hdeg_bd := (negatedRoots_degree_bounds d hex hγ'R).2
  have hdeg_ev := negatedRoots_degree_even d red hγ'R
  obtain ⟨k, hk⟩ := hdeg_ev
  have hcases : d.degree γ' = 2 ∨ d.degree γ' = 4 := by omega
  -- Also γ' ∈ d.roots since γ' + γ' = ∑ m_β β with m_β ≥ 0 and > 0
  have hγ'_root : γ' ∈ d.roots := by
    have htw := hex.twice hγ'Γ
    have hht := congrArg d.height htw
    rw [d.height_add] at hht
    simp only [Data.height, sum_pair] at hht
    have hnn_ht : 0 ≤ ∑ β ∈ d.cascade, Lattice.pair (Lattice.pair γ' (d.coroot β) • β) d.twiceRho :=
      Finset.sum_nonneg fun β hβ => by
        rw [smul_pair]
        exact mul_nonneg (hγ'nn β hβ) (hsupp.positive β (d.recursion.subset hβ)).le
    have hne0 : ∃ β ∈ d.cascade, 0 < Lattice.pair γ' (d.coroot β) := by
      by_contra hall
      push Not at hall
      have h0 : ∑ β ∈ d.cascade, Lattice.pair γ' (d.coroot β) = 0 :=
        Finset.sum_eq_zero fun β hβ => le_antisymm (hall β hβ) (hγ'nn β hβ)
      omega
    obtain ⟨β₀, hβ₀, hβ₀_pos⟩ := hne0
    have hht_pos : 0 < d.height γ' := by
      have hlt : 0 < Lattice.pair (Lattice.pair γ' (d.coroot β₀) • β₀) d.twiceRho := by
        rw [smul_pair]
        exact mul_pos hβ₀_pos (hsupp.positive β₀ (d.recursion.subset hβ₀))
      have hle := Finset.single_le_sum (f := fun β => Lattice.pair (Lattice.pair γ' (d.coroot β) • β) d.twiceRho)
        (fun β hβ => by rw [smul_pair]; exact mul_nonneg (hγ'nn β hβ) (hsupp.positive β (d.recursion.subset hβ)).le) hβ₀
      rw [Data.height]
      omega
    rcases (d.mem_signedRoots γ').mp hγ's with hpos | hneg
    · exact hpos
    · have h1 := hsupp.positive (-γ') hneg
      rw [height, neg_pair] at h1
      rw [height] at hht_pos
      omega
  rcases hcases with hdeg2 | hdeg4
  · -- Case A: d.degree γ' = 2
    by_cases hsum_ex : ∃ β ∈ d.cascade, γ' + β ∈ d.roots
    · obtain ⟨β, hβ, hsum_r⟩ := hsum_ex
      have hβ_r : β ∈ d.roots := d.recursion.subset hβ
      by_cases hγ'β : γ' = β
      · rw [hγ'β]; exact hpos_cascade β hβ
      -- Show either γ' ∈ cascade or γ' is conjugate to -β via s_{γ'+β}
      -- First check if ⟨γ', β^∨⟩ = 0 or > 0
      have hβ_pos_met : 0 < d.metric β β := d.metric_pos ((d.positive β).mp hβ_r).1
      have hγ'_pos_met : 0 < d.metric γ' γ' := d.metric_pos ((d.positive γ').mp hγ'_root).1
      have hsum_pos_met : 0 < d.metric (γ' + β) (γ' + β) := d.metric_pos ((d.positive _).mp hsum_r).1
      by_cases hmβ : Lattice.pair γ' (d.coroot β) = 0
      · -- γ' ⊥ β and γ' + β ∈ d.roots: metric(γ'+β) = metric(γ') + metric(β),
        -- and ⟨γ'+β, β^∨⟩ = 2 forces metric(γ') = metric(β) and s_{γ'+β}(γ') = -β!
        have hmet_orth : d.metric γ' β = 0 := by
          have h := d.metric_pair hβ_r γ'
          rw [hmβ, zero_mul] at h; omega
        have hmet_sum : d.metric (γ' + β) (γ' + β) = d.metric γ' γ' + d.metric β β := by
          rw [metric_add_self, hmet_orth]; ring
        have hpair_sum : Lattice.pair (γ' + β) (d.coroot β) = 2 := by
          rw [add_pair, hmβ, zero_add, (d.reflection β hβ_r).1]
        have hrel1 : 2 * d.metric β β = Lattice.pair β (d.coroot (γ' + β)) *
            (d.metric γ' γ' + d.metric β β) := by
          have h1 := d.metric_pair hβ_r (γ' + β)
          have h2 := d.metric_pair hsum_r β
          rw [hpair_sum] at h1
          rw [hmet_sum, d.metric_symm β (γ' + β)] at h2
          omega
        have hk_pos : 0 < Lattice.pair β (d.coroot (γ' + β)) := by nlinarith
        have hk_lt2 : Lattice.pair β (d.coroot (γ' + β)) < 2 := by nlinarith
        have hk1 : Lattice.pair β (d.coroot (γ' + β)) = 1 := by omega
        have hmet_eq : d.metric γ' γ' = d.metric β β := by rw [hk1, one_mul] at hrel1; omega
        have hpair_γ' : Lattice.pair γ' (d.coroot (γ' + β)) = 1 := by
          have h2 := d.metric_pair hsum_r γ'
          have h3 : d.metric γ' (γ' + β) = d.metric β β := by
            rw [d.metric_symm, metric_add, d.metric_symm β γ', hmet_eq, hmet_orth, add_zero]
          rw [hmet_sum, hmet_eq, h3] at h2
          nlinarith
        have hs : d.rootReflection (γ' + β) γ' = -β := by
          rw [d.reflection_apply, hpair_γ', one_smul]; abel
        have hβw : d.w₀ β = -β := mem_Γ_w0 (hex.root_gamma hw β hβ)
        have hsum_w : d.w₀ (γ' + β) = -(γ' + β) := by rw [map_add, hγ'w, hβw]; abel
        have h0 := fixed_by_J_n_weight_orbits hsupp hnod hrank p hn2 himp hfix hsum_r hsum_w
          (hneg_cascade β hβ)
        have hs' : d.rootReflection (γ' + β) (-β) = γ' := by
          rw [← hs, reflection_involutive hsum_r]
        rwa [hs'] at h0
      · -- ⟨γ', β^∨⟩ > 0 and γ' + β ∈ d.roots: since ∑ m_δ = 2 and m_δ ≥ 0, m_β ∈ {1, 2}.
        have hmβ_pos : 0 < Lattice.pair γ' (d.coroot β) := lt_of_le_of_ne (hγ'nn β hβ) (Ne.symm hmβ)
        have hmβ_le2 : Lattice.pair γ' (d.coroot β) ≤ 2 := by
          have hle := Finset.single_le_sum (f := fun δ => Lattice.pair γ' (d.coroot δ))
            (fun δ hδ => hγ'nn δ hδ) hβ
          omega
        by_cases hmβ2 : Lattice.pair γ' (d.coroot β) = 2
        · -- Then m_δ = 0 for all δ ≠ β, so 2γ' = 2β ⇒ γ' = β, contradicting hγ'β!
          have hother : ∀ δ ∈ d.cascade, δ ≠ β → Lattice.pair γ' (d.coroot δ) = 0 := by
            intro δ hδ hδβ
            by_contra hnz
            have h1 : 0 < Lattice.pair γ' (d.coroot δ) := lt_of_le_of_ne (hγ'nn δ hδ) (Ne.symm hnz)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (show ({β, δ} : Finset F.P) ⊆ d.cascade from Finset.insert_subset hβ (Finset.singleton_subset_iff.mpr hδ))
              (fun x hx _ => hγ'nn x hx)
            rw [Finset.sum_pair hδβ.symm] at hle
            omega
          have htw := hex.twice hγ'Γ
          rw [Finset.sum_eq_single β (fun δ hδ hδβ => by rw [hother δ hδ hδβ, zero_smul])
            (fun h => (h hβ).elim), hmβ2, show (2 : ℤ) • β = β + β by rw [two_smul]] at htw
          have hdiff : d.metric (γ' - β) (γ' - β) = 0 := by
            have h0 : (γ' - β) + (γ' - β) = 0 := by
              have : (γ' + γ') - (β + β) = 0 := sub_eq_zero.mpr htw
              convert this using 1; abel
            have hm := congrArg (fun x => d.metric x x) h0
            have h4 : d.metric ((γ' - β) + (γ' - β)) ((γ' - β) + (γ' - β)) =
                4 * d.metric (γ' - β) (γ' - β) := by
              rw [metric_add_self]; ring
            rw [h4, metric_zero] at hm; omega
          exact absurd (sub_eq_zero.mp (by by_contra hne; exact (d.metric_pos hne).ne' hdiff)) hγ'β
        · have hmβ1 : Lattice.pair γ' (d.coroot β) = 1 := by omega
          have hmet_gb : 2 * d.metric γ' β = d.metric β β := by
            simpa only [hmβ1, one_mul] using (d.metric_pair hβ_r γ').symm
          have hmet_sum : d.metric (γ' + β) (γ' + β) = d.metric γ' γ' + 2 * d.metric β β := by
            rw [metric_add_self]; omega
          have hpair_sum : Lattice.pair (γ' + β) (d.coroot β) = 3 := by
            rw [add_pair, hmβ1, (d.reflection β hβ_r).1]; rfl
          have hrel1 : 3 * d.metric β β = Lattice.pair β (d.coroot (γ' + β)) *
              (d.metric γ' γ' + 2 * d.metric β β) := by
            have h1 := d.metric_pair hβ_r (γ' + β)
            have h2 := d.metric_pair hsum_r β
            rw [hpair_sum] at h1
            rw [hmet_sum, d.metric_symm β (γ' + β)] at h2
            omega
          have hk_pos : 0 < Lattice.pair β (d.coroot (γ' + β)) := by nlinarith
          have hk_lt2 : Lattice.pair β (d.coroot (γ' + β)) < 2 := by nlinarith
          have hk1 : Lattice.pair β (d.coroot (γ' + β)) = 1 := by omega
          have hmet_eq : d.metric γ' γ' = d.metric β β := by rw [hk1, one_mul] at hrel1; omega
          have hnβ1 : Lattice.pair β (signedCoroot d γ') = 1 := by
            have h2 := signedCoroot_metric_pair d hγ's β
            rw [d.metric_symm β γ', hmet_gb, hmet_eq] at h2
            nlinarith
          exact hconj_to_cascade hγ'R hβ hmβ1 hnβ1
    · -- No β ∈ d.cascade has γ' + β ∈ d.roots! So Ad(u) preserves weightProj (-γ') v!
      push Not at hsum_ex
      have hnegR : -γ' ∈ negatedRoots d :=
        (mem_negatedRoots d).mpr ⟨(d.mem_signedRoots (-γ')).mpr (Or.inr (by rwa [neg_neg])),
          by rw [map_neg, hγ'w]⟩
      have hneg_deg : d.degree (-γ') = -2 := by
        rw [Data.degree, neg_pair, show Lattice.pair γ' d.η = d.degree γ' from rfl, hdeg2]
      have hneg_zero : d.weightProj (-γ') v = 0 := by
        rw [← upperProduct_preserves_short_deg2_proj hsupp hex hw p hv_supp hγ'_root hdeg2 hsum_ex]
        exact hneg2 (-γ') hnegR hneg_deg
      have h0 := fixed_by_J_n_weight_orbits hsupp hnod hrank p hn2 himp hfix hγ'_root hγ'w hneg_zero
      rwa [map_neg, d.reflection_neg γ' hγ'_root, neg_neg] at h0
  · -- Case B: d.degree γ' = 4
    -- Since ∑ m_β = 4 = ∑ m_β n_β and m_β ≤ m_β n_β for all β ∈ cascade,
    -- every β with m_β > 0 has n_β = 1!
    have hprod_ge : ∀ β ∈ d.cascade,
        Lattice.pair γ' (d.coroot β) ≤
          Lattice.pair γ' (d.coroot β) * Lattice.pair β (signedCoroot d γ') := fun β hβ => by
      have h1 := pair_abs_le_prod d hγ's (d.recursion.subset hβ)
      rwa [abs_of_nonneg (hγ'nn β hβ)] at h1
    have hprod_eq : ∀ β ∈ d.cascade,
        Lattice.pair γ' (d.coroot β) =
          Lattice.pair γ' (d.coroot β) * Lattice.pair β (signedCoroot d γ') := by
      have hdiff0 : ∑ β ∈ d.cascade,
          (Lattice.pair γ' (d.coroot β) * Lattice.pair β (signedCoroot d γ') -
            Lattice.pair γ' (d.coroot β)) = 0 := by
        rw [Finset.sum_sub_distrib, hnorm, ← hdeg_eq, hdeg4, sub_self]
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => sub_nonneg.mpr (hprod_ge β hβ))).mp hdiff0
      exact fun β hβ => (sub_eq_zero.mp (hall0 β hβ)).symm
    -- Show ∃ β ∈ d.cascade with m_β = 1 (then n_β = 1 too, and hconj_to_cascade closes it!)
    have hex_one : ∃ β ∈ d.cascade, Lattice.pair γ' (d.coroot β) = 1 := by
      by_contra hno1
      push Not at hno1
      -- Every nonzero m_β is ≥ 2; since ∑ m_β = 4, either one is 4 (⇒ γ' = 2β, NoDouble!)
      -- or two are 2 (⇒ γ' = β₁ + β₂, no_mix!).
      have hge2 : ∀ β ∈ d.cascade, Lattice.pair γ' (d.coroot β) ≠ 0 → 2 ≤ Lattice.pair γ' (d.coroot β) := by
        intro β hβ hnz
        have h0 := hγ'nn β hβ
        have h1 := hno1 β hβ
        omega
      let S := d.cascade.filter (fun β => Lattice.pair γ' (d.coroot β) ≠ 0)
      have hS_sum : ∑ β ∈ S, Lattice.pair γ' (d.coroot β) = 4 := by
        rw [← hdeg4, hdeg_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases h : Lattice.pair γ' (d.coroot β) = 0 <;> simp [h]
      have hS_card_le : 2 * (S.card : ℤ) ≤ 4 := by
        calc 2 * (S.card : ℤ) = ∑ _β ∈ S, (2 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ β ∈ S, Lattice.pair γ' (d.coroot β) :=
              Finset.sum_le_sum fun β hβ => hge2 β (Finset.mem_filter.mp hβ).1 (Finset.mem_filter.mp hβ).2
          _ = 4 := hS_sum
      have hS_ne : S.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hS_sum
        omega
      have hcard_cases : S.card = 1 ∨ S.card = 2 := by
        have hpos : 0 < S.card := Finset.card_pos.mpr hS_ne
        omega
      rcases hcard_cases with hcard1 | hcard2
      · obtain ⟨β, hS_eq⟩ := Finset.card_eq_one.mp hcard1
        have hβS : β ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self β
        have hβc : β ∈ d.cascade := (Finset.mem_filter.mp hβS).1
        have hm4 : Lattice.pair γ' (d.coroot β) = 4 := by
          rw [hS_eq, Finset.sum_singleton] at hS_sum; exact hS_sum
        have htw := hex.twice hγ'Γ
        have hsum_c : ∑ δ ∈ d.cascade, Lattice.pair γ' (d.coroot δ) • δ = (4 : ℤ) • β := by
          rw [Finset.sum_eq_single β]
          · rw [hm4]
          · intro δ hδ hδβ
            have h0 : Lattice.pair γ' (d.coroot δ) = 0 := by
              by_contra hnz
              have hmem : δ ∈ S := Finset.mem_filter.mpr ⟨hδ, hnz⟩
              rw [hS_eq, Finset.mem_singleton] at hmem
              exact hδβ hmem
            rw [h0, zero_smul]
          · intro h; exact (h hβc).elim
        rw [hsum_c] at htw
        have hγ'_eq : γ' = β + β := by
          have h0 : (γ' - (β + β)) + (γ' - (β + β)) = 0 := by
            have h4 : (4 : ℤ) • β = (β + β) + (β + β) := by
              rw [show (4 : ℤ) = (1 + 1) + (1 + 1) from rfl, add_smul, add_smul, one_smul]
            rw [h4] at htw
            have := sub_eq_zero.mpr htw
            convert this using 1; abel
          have hm := congrArg (fun x => d.metric x x) h0
          have h4' : d.metric ((γ' - (β + β)) + (γ' - (β + β))) ((γ' - (β + β)) + (γ' - (β + β))) =
              4 * d.metric (γ' - (β + β)) (γ' - (β + β)) := by
            rw [metric_add_self]; ring
          rw [h4', metric_zero] at hm
          exact sub_eq_zero.mp (by by_contra hne; exact (d.metric_pos hne).ne' (by omega))
        rw [hγ'_eq] at hγ'_root
        exact hnod β (d.recursion.subset hβc) hγ'_root
      · obtain ⟨β₁, β₂, hne12, hS_eq⟩ := Finset.card_eq_two.mp hcard2
        have hβ₁S : β₁ ∈ S := by rw [hS_eq]; simp
        have hβ₂S : β₂ ∈ S := by rw [hS_eq]; simp
        have hβ₁c : β₁ ∈ d.cascade := (Finset.mem_filter.mp hβ₁S).1
        have hβ₂c : β₂ ∈ d.cascade := (Finset.mem_filter.mp hβ₂S).1
        have hm1_ge := hge2 β₁ hβ₁c (Finset.mem_filter.mp hβ₁S).2
        have hm2_ge := hge2 β₂ hβ₂c (Finset.mem_filter.mp hβ₂S).2
        rw [hS_eq, Finset.sum_pair hne12] at hS_sum
        have hm1 : Lattice.pair γ' (d.coroot β₁) = 2 := by omega
        have hm2 : Lattice.pair γ' (d.coroot β₂) = 2 := by omega
        have htw := hex.twice hγ'Γ
        have hsum_c : ∑ δ ∈ d.cascade, Lattice.pair γ' (d.coroot δ) • δ =
            (2 : ℤ) • β₁ + (2 : ℤ) • β₂ := by
          have h1 : ∑ δ ∈ d.cascade, Lattice.pair γ' (d.coroot δ) • δ =
              ∑ δ ∈ S, Lattice.pair γ' (d.coroot δ) • δ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun δ _ => ?_
            by_cases h : Lattice.pair γ' (d.coroot δ) = 0 <;> simp [h]
          rw [h1, hS_eq, Finset.sum_pair hne12, hm1, hm2]
        rw [hsum_c] at htw
        have hγ'_eq : γ' = (1 : ℤ) • β₁ + (1 : ℤ) • β₂ := by
          have h0 : (γ' - (β₁ + β₂)) + (γ' - (β₁ + β₂)) = 0 := by
            have h2 : (2 : ℤ) • β₁ + (2 : ℤ) • β₂ = (β₁ + β₂) + (β₁ + β₂) := by
              rw [two_smul, two_smul]; abel
            rw [h2] at htw
            have := sub_eq_zero.mpr htw
            convert this using 1; abel
          have hm := congrArg (fun x => d.metric x x) h0
          have h4' : d.metric ((γ' - (β₁ + β₂)) + (γ' - (β₁ + β₂))) ((γ' - (β₁ + β₂)) + (γ' - (β₁ + β₂))) =
              4 * d.metric (γ' - (β₁ + β₂)) (γ' - (β₁ + β₂)) := by
            rw [metric_add_self]; ring
          rw [h4', metric_zero] at hm
          have heq : γ' = β₁ + β₂ := by
            apply sub_eq_zero.mp
            by_contra hne
            exact (d.metric_pos hne).ne' (by omega)
          rw [heq, one_smul, one_smul]
        obtain ⟨u, hu_ne, hu_w⟩ := d.signedRoot_exists ⟨γ', hγ's⟩
        change F.T.Weight γ' u at hu_w
        rw [hγ'_eq] at hu_w
        exact hu_ne (hsupp.no_mix hβ₁c hβ₂c hne12 (show (1 : ℤ) ≠ 0 by decide)
          (show (1 : ℤ) ≠ 0 by decide) hu_w)
    obtain ⟨β, hβ, hm1⟩ := hex_one
    have hn1 : Lattice.pair β (signedCoroot d γ') = 1 := by
      have h := hprod_eq β hβ
      rw [hm1, one_mul] at h
      exact h.symm
    exact hconj_to_cascade hγ'R hβ hm1 hn1

/-- Lemma `lem:rigid` (at `n`, classification-free): no nonzero `J_n`-fixed vector `v ∈ G.lie`
maps under `Ad(u)` to a pure `η`-weight `-4` vector. -/
theorem lem_rigid_at_n (red : G.Reductive)
    (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (p : d.RootGroups)
    {n : G.Point K} (hn2 : n * n = 1) (himp : F.Implements n d.w₀.toLinearMap) {v : G.lie}
    (hfix : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v = v)
    (hpure4 : ∀ γ : F.P, d.degree γ ≠ -4 → d.weightProj γ (localAd (p.upperProduct 1) v) = 0) :
    v = 0 := by
  have hv_supp := fixed_by_n_torus_support hsupp hn2 himp hfix
  have hv_root := classification_free_root_vanishing red hsupp hnod hrank hex hw p hn2 himp hfix
    (fun γ _ hdeg => hpure4 γ (by omega))
  have hv0 : F.T.Weight 0 v := by
    have h0 : d.weightProj 0 v = v := by
      conv_rhs => rw [← d.adSplit.sum_proj v]
      by_cases hmem : (0 : F.P) ∈ d.adSplit.support v
      · symm
        rw [Finset.sum_eq_single 0]
        · rfl
        · intro b _ hb0
          rw [adSplit_proj_eq]
          by_cases hbR : b ∈ negatedRoots d
          · exact hv_root b hbR
          · exact hv_supp b hbR hb0
        · intro hnot; exact (hnot hmem).elim
      · rw [weightProj_eq_zero_of_not_mem_support v hmem]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [adSplit_proj_eq]
        have hb0 : b ≠ 0 := fun h => hmem (h ▸ hb)
        by_cases hbR : b ∈ negatedRoots d
        · exact hv_root b hbR
        · exact hv_supp b hbR hb0
    rw [← h0]
    exact d.adEig.mp (d.adSplit.weight_proj 0 v)
  have hu_zero : localAd (p.upperProduct 1) v = 0 := by
    rw [← d.adSplit.sum_proj (localAd (p.upperProduct 1) v)]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases hdeg : d.degree γ = -4
    · exact upperProduct_toral_nonneg_degree hex hw p hv0 (by omega)
    · exact hpure4 γ hdeg
  exact (localAdEquiv (p.upperProduct 1)).injective (hu_zero.trans (map_zero _).symm)

/-- Classification-free rigidity at `n` (`math/splitting.md` L88): any two `J_n`-fixed vectors
`v₁, v₂ ∈ N` (`G.rsq v_i = 0`) whose `Ad(u)` images have the same `η`-weight `-2` components
are equal (`v₁ = v₂`). -/
theorem rigidity_at_n (red : G.Reductive)
    (hsupp : d.RootSupport) (hnod : d.NoDouble) (hrank : d.RootRank)
    (hex : d.Expansion) (hw : d.InvolutiveLongest) (p : d.RootGroups)
    {n : G.Point K} (hn2 : n * n = 1) (himp : F.Implements n d.w₀.toLinearMap)
    {v₁ v₂ : G.lie} (hsq₁ : G.rsq v₁ = 0) (hsq₂ : G.rsq v₂ = 0)
    (hfix₁ : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v₁ = v₁)
    (hfix₂ : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v₂ = v₂)
    (hneg2 : ∀ γ ∈ negatedRoots d, d.degree γ = -2 →
      d.weightProj γ (localAd (p.upperProduct 1) v₁) =
      d.weightProj γ (localAd (p.upperProduct 1) v₂)) :
    v₁ = v₂ := by
  let v : G.lie := v₁ + v₂
  have hfix : ∀ g : G.Point K, g * n * g⁻¹ = n → localAd g v = v := fun g hg => by
    dsimp only [v]; rw [map_add, hfix₁ g hg, hfix₂ g hg]
  have hneg2_v : ∀ γ ∈ negatedRoots d, d.degree γ = -2 →
      d.weightProj γ (localAd (p.upperProduct 1) v) = 0 := fun γ hγ hdeg => by
    dsimp only [v]
    rw [map_add, map_add, hneg2 γ hγ hdeg, lie_add_self]
  have hv_supp := fixed_by_n_torus_support hsupp hn2 himp hfix
  have hv_root := classification_free_root_vanishing red hsupp hnod hrank hex hw p hn2 himp hfix hneg2_v
  have hv0 : F.T.Weight 0 v := by
    have h0 : d.weightProj 0 v = v := by
      conv_rhs => rw [← d.adSplit.sum_proj v]
      by_cases hmem : (0 : F.P) ∈ d.adSplit.support v
      · symm
        rw [Finset.sum_eq_single 0]
        · rfl
        · intro b _ hb0
          rw [adSplit_proj_eq]
          by_cases hbR : b ∈ negatedRoots d
          · exact hv_root b hbR
          · exact hv_supp b hbR hb0
        · intro hnot; exact (hnot hmem).elim
      · rw [weightProj_eq_zero_of_not_mem_support v hmem]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [adSplit_proj_eq]
        have hb0 : b ≠ 0 := fun h => hmem (h ▸ hb)
        by_cases hbR : b ∈ negatedRoots d
        · exact hv_root b hbR
        · exact hv_supp b hbR hb0
    rw [← h0]
    exact d.adEig.mp (d.adSplit.weight_proj 0 v)
  have hv_toral : v ∈ subgroupLie F.T.τ.range := hrank.central v hv0
  -- Next show F.T.dChar α v = 0 for every α ∈ R⁺ using q_α(t) ∈ J_n!
  have hdChar_zero : ∀ α ∈ d.roots, d.w₀ α = -α → F.T.dChar α v = 0 := by
    intro α hα hα_neg
    obtain ⟨r', hr'⟩ := Root.exists_n_compatible hsupp hnod hrank hn2 himp hα hα_neg (p.root α hα)
    have hq_fix : ∀ t : K, localAd (Root.q r' t) v = v := fun t => by
      apply hfix (Root.q r' t)
      rw [Root.q_inv r' t]
      have hc := hr'.q_comm hn2 hα t
      calc Root.q r' t * n * Root.q r' t = Root.q r' t * (n * Root.q r' t * n) * n := by
            simp only [mul_assoc, hn2, mul_one]
        _ = Root.q r' t * Root.q r' t * n := by rw [hc]
        _ = n := by rw [← Root.q_add r', CharTwo.add_self_eq_zero, Root.q_zero r', one_mul]
    -- Conjugate by r'.plus.u 1: r'.minus.u t fixes w := localAd (r'.plus.u 1) v!
    let w := localAd (r'.plus.u 1) v
    have hw_fix : ∀ t : K, localAd (r'.minus.u t) w = w := fun t => by
      have hp : r'.plus.u 1 * r'.plus.u 1 = 1 := by
        rw [← r'.plus.add, CharTwo.add_self_eq_zero, r'.plus.zero]
      calc localAd (r'.minus.u t) w
          = localAd (r'.plus.u 1) (localAd (Root.q r' t) v) := by
            dsimp only [w, Root.q]
            rw [← localAd_mul, ← localAd_mul]
            congr 1
            simp only [mul_assoc]
            rw [← mul_assoc (r'.plus.u 1) (r'.plus.u 1), hp, one_mul]
        _ = w := by rw [hq_fix t]
    -- Compute w = localAd (r'.plus.u 1) v = v + (F.T.dChar α v) • r'.plus.vector!
    have hw_eq : w = v + F.T.dChar α v • r'.plus.vector := by
      obtain ⟨N, hN, hexp⟩ := r'.plus.expansion v
      dsimp only [w]
      rw [hexp]
      have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range N).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1,
        pow_zero, one_smul, Parameter.term_zero, pow_one, one_smul, Parameter.term_one,
        F.T.tangent_ad hv_toral r'.plus.vector_weight]
      have hrest : ∑ x ∈ (Finset.range N).erase 0 |>.erase 1,
          (1 : K) ^ x • r'.plus.term v x = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have ht0 : r'.plus.term v m = 0 := by
          have hw_m := r'.plus.term_weight hv0 m
          rw [zero_add] at hw_m
          exact hsupp.multiple hnod hα m (by omega) _ hw_m
        rw [ht0, smul_zero]
      rw [hrest, add_zero]
    -- Expand localAd (r'.minus.u t) w in powers of t and take coefficient 1 in weight -α!
    have hterm1_zero : d.weightProj (-α) (r'.minus.term w 1) = 0 := by
      -- Since localAd (r'.minus.u t) w = w for all t, r'.minus.series w f = C (w.val.lin f)!
      have hser : r'.minus.term w 1 = 0 := by
        apply Subtype.ext; apply Dual.ext; intro f
        rw [Parameter.term_apply]
        have hpoly : r'.minus.series w f = C (w.val.lin f) := by
          apply Polynomial.funext; intro t
          rw [Parameter.series_eval, hw_fix t, eval_C]
        rw [hpoly, coeff_C, ite_eq_right one_ne_zero]
        rfl
      rw [hser, map_zero]
    have had_split : G.model.ad (v + F.T.dChar α v • r'.plus.vector) r'.minus.vector =
        G.model.ad v r'.minus.vector + F.T.dChar α v • G.model.ad r'.plus.vector r'.minus.vector := by
      apply Subtype.ext
      rw [G.model_ad]
      change (v.val + F.T.dChar α v • r'.plus.vector.val) * r'.minus.vector.val +
          r'.minus.vector.val * (v.val + F.T.dChar α v • r'.plus.vector.val) =
        (G.model.ad v r'.minus.vector).val +
          F.T.dChar α v • (G.model.ad r'.plus.vector r'.minus.vector).val
      rw [G.model_ad, G.model_ad, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
      abel
    rw [Parameter.term_one, hw_eq, had_split,
      F.T.tangent_ad hv_toral r'.minus.vector_weight,
      F.T.dChar_neg hv_toral α, CharTwo.neg_eq (F.T.dChar α v)] at hterm1_zero
    have hα0 : α ≠ 0 := ((d.positive α).mp hα).1
    have hsym_ad : G.model.ad r'.plus.vector r'.minus.vector = r'.corootTangent := by
      have h1 : G.model.ad r'.plus.vector r'.minus.vector =
          G.model.ad r'.minus.vector r'.plus.vector := by
        apply Subtype.ext; rw [G.model_ad, G.model_ad, add_comm]
      rw [h1, r'.coroot_bracket hα]
    rw [hsym_ad, map_add, map_smul, map_smul,
      d.weightProj_same r'.minus.vector_weight,
      d.weightProj_other (neg_ne_zero.mpr hα0) (F.T.tangent_weight_zero r'.coroot_mem),
      smul_zero, add_zero] at hterm1_zero
    exact (smul_eq_zero.mp hterm1_zero).resolve_right (r'.minus_vector hsupp hnod hα)
  -- Show G.model.ad v v₁ = 0 using support of v₁ on R ∪ {0} and hdChar_zero!
  have had_zero : G.model.ad v v₁ = 0 := by
    have hv₁_supp := fixed_by_n_torus_support hsupp hn2 himp hfix₁
    rw [← d.adSplit.sum_proj v₁, map_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [F.T.tangent_ad hv_toral (d.adEig.mp (d.adSplit.weight_proj γ v₁))]
    by_cases hγ0 : γ = 0
    · rw [hγ0, F.T.dChar_zero hv_toral, zero_smul]
    · by_cases hγR : γ ∈ negatedRoots d
      · have hγs := ((mem_negatedRoots d).mp hγR).1
        have hγw := ((mem_negatedRoots d).mp hγR).2
        rcases (d.mem_signedRoots γ).mp hγs with hpos | hneg
        · rw [hdChar_zero γ hpos hγw, zero_smul]
        · have hneg_w : d.w₀ (-γ) = -(-γ) := by rw [map_neg, hγw]
          rw [show F.T.dChar γ v = F.T.dChar (-(-γ)) v by rw [neg_neg],
            F.T.dChar_neg hv_toral (-γ), hdChar_zero (-γ) hneg hneg_w, neg_zero, zero_smul]
      · rw [adSplit_proj_eq, hv₁_supp γ hγR hγ0, smul_zero]
  have had_symm : G.model.ad v₁ v₂ = 0 := by
    have h1 : G.model.ad v₁ v₂ = G.model.ad v v₁ := by
      apply Subtype.ext
      rw [G.model_ad, G.model_ad]
      dsimp only [v]
      change v₁.val * v₂.val + v₂.val * v₁.val =
        (v₁.val + v₂.val) * v₁.val + v₁.val * (v₁.val + v₂.val)
      rw [add_mul, mul_add]
      have hsq_cancel : v₁.val * v₁.val + v₁.val * v₁.val = 0 := by
        apply Dual.ext; intro f
        change (v₁.val * v₁.val).lin f + (v₁.val * v₁.val).lin f = 0
        exact CharTwo.add_self_eq_zero _
      calc v₁.val * v₂.val + v₂.val * v₁.val
          = (v₁.val * v₁.val + v₁.val * v₁.val) + (v₁.val * v₂.val + v₂.val * v₁.val) := by
            rw [hsq_cancel, zero_add]
        _ = v₁.val * v₁.val + v₂.val * v₁.val + (v₁.val * v₁.val + v₁.val * v₂.val) := by abel
    rw [h1, had_zero]
  have hv_rsq : G.rsq v = 0 := by
    dsimp only [v]
    rw [lie_rsq_add_ad, hsq₁, hsq₂, had_symm, add_zero, add_zero]
  have hv_zero : v = 0 := toral_rsq_eq_zero hv_toral hv_rsq
  have h := congrArg (· + v₂) hv_zero
  dsimp only [v] at h
  rwa [zero_add, add_assoc, lie_add_self, add_zero] at h

end RigidityAtN

/-! ### Part 3: Induced equivariant point map `ψ_φ` and unconditional uniqueness of `IsSplitting` -/

section InducedPointMap

private theorem add_sq_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm b a,
    add_assoc, ← add_assoc (a * b), CharTwo.add_self_eq_zero, zero_add]

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

private def coneSqrt (X : G.AlgebraAction G.Cone) (α : X.firstInvariants →ₐ[K] K) (x : G.Cone) : K :=
  (square_roots K (α ⟨x ^ 2, X.squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)⟩)).choose

private theorem coneSqrt_sq (X : G.AlgebraAction G.Cone) (α : X.firstInvariants →ₐ[K] K) (x : G.Cone) :
    (coneSqrt X α x) ^ 2 = α ⟨x ^ 2, X.squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)⟩ :=
  (square_roots K _).choose_spec

/-- Any `K`-algebra hom from `X.firstInvariants` to `K` (over `[IsAlgClosed K]`)
extends uniquely to `G.Cone →ₐ[K] K` by taking square roots. -/
def extendFromConeFirst (X : G.AlgebraAction G.Cone) (α : X.firstInvariants →ₐ[K] K) :
    G.Cone →ₐ[K] K where
  toFun := coneSqrt X α
  map_one' := by
    apply frobenius_inj K 2
    simp only [frobenius_def, coneSqrt_sq]
    have h1 : (⟨(1 : G.Cone) ^ 2, X.squares_le (Algebra.subset_adjoin ⟨1, rfl⟩)⟩ :
        X.firstInvariants) = 1 := Subtype.ext (one_pow 2)
    rw [h1, map_one, one_pow]
  map_mul' x y := by
    apply frobenius_inj K 2
    simp only [frobenius_def, mul_pow, coneSqrt_sq]
    rw [← map_mul]
    congr 1
  map_zero' := by
    apply frobenius_inj K 2
    simp only [frobenius_def, coneSqrt_sq]
    have h0 : (⟨(0 : G.Cone) ^ 2, X.squares_le (Algebra.subset_adjoin ⟨0, rfl⟩)⟩ :
        X.firstInvariants) = 0 := Subtype.ext (zero_pow (by decide))
    rw [h0, map_zero, zero_pow (by decide)]
  map_add' x y := by
    apply frobenius_inj K 2
    simp only [frobenius_def, add_sq_char2, coneSqrt_sq]
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change (x + y) ^ 2 = x ^ 2 + y ^ 2
    rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq, mul_comm y x, add_assoc, ← add_assoc (x * y),
      show x * y + x * y = (1 + 1 : K) • (x * y) by rw [add_smul, one_smul],
      CharTwo.add_self_eq_zero, zero_smul, zero_add]
  commutes' c := by
    apply frobenius_inj K 2
    simp only [frobenius_def, coneSqrt_sq]
    have hc : (⟨(algebraMap K G.Cone c) ^ 2,
          X.squares_le (Algebra.subset_adjoin ⟨algebraMap K G.Cone c, rfl⟩)⟩ :
          X.firstInvariants) =
        algebraMap K X.firstInvariants (c ^ 2) :=
      Subtype.ext (map_pow (algebraMap K G.Cone) c 2).symm
    rw [hc, AlgHom.commutes]
    rfl

theorem extendFromConeFirst_apply (X : G.AlgebraAction G.Cone) (α : X.firstInvariants →ₐ[K] K)
    (b : X.firstInvariants) :
    extendFromConeFirst X α b.val = α b := by
  apply frobenius_inj K 2
  simp only [frobenius_def]
  change (coneSqrt X α b.val) ^ 2 = (α b) ^ 2
  rw [coneSqrt_sq, ← map_pow]
  rfl

/-- Convert a `K`-point of `G.Cone` into a vector `v ∈ G.lie` with `G.rsq v = 0`. -/
def lieOfConePoint (p : G.Cone →ₐ[K] K) : {v : G.lie // G.rsq v = 0} :=
  let u := G.conePoints (R := K) p
  ⟨⟨Dual.ofLin G u.val, u.property.1⟩, Subtype.ext u.property.2⟩

omit [IsAlgClosed K] in
theorem coneEval_lieOfConePoint (p : G.Cone →ₐ[K] K) :
    coneEval (lieOfConePoint p).1 (lieOfConePoint p).2 = p := by
  apply (G.conePoints (R := K)).injective
  apply Subtype.ext
  exact coneEval_vector (lieOfConePoint p).1 (lieOfConePoint p).2

/-- Given any equivariant isomorphism `φ : G.FirstExt ≃ₐ[K] G.T`, the induced `G(K)`-equivariant
point map `ψ_φ : {g // g^2 = 1} → {v // G.rsq v = 0}`. -/
def conePointOfSplitting (φ : G.FirstExt ≃ₐ[K] G.T) (g : G.Point K) (hg : g ^ 2 = 1) :
    {v : G.lie // G.rsq v = 0} :=
  lieOfConePoint (extendFromConeFirst (G.coneAction red.smooth)
    ((((involutionEval g hg).comp (G.involutionAction red.smooth).firstInvariants.val).comp
      (red.tateEvaluation.toAlgHom.comp φ.toAlgHom)).comp
      red.extEvaluation.symm.toAlgHom))

theorem conePointOfSplitting_eval (φ : G.FirstExt ≃ₐ[K] G.T) (g : G.Point K) (hg : g ^ 2 = 1)
    (a : G.FirstExt) :
    coneEval (conePointOfSplitting red φ g hg).1 (conePointOfSplitting red φ g hg).2
      (red.extEvaluation a).val =
    involutionEval g hg (red.tateEvaluation (φ a)).val := by
  rw [conePointOfSplitting, coneEval_lieOfConePoint, extendFromConeFirst_apply]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    Subalgebra.coe_val]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem conj_sq_one {g h : G.Point K} (hg : g ^ 2 = 1) : (h * g * h⁻¹) ^ 2 = 1 := by
  rw [sq]
  calc h * g * h⁻¹ * (h * g * h⁻¹) = h * g * (h⁻¹ * h) * g * h⁻¹ := by simp only [mul_assoc]
    _ = h * (g * g) * h⁻¹ := by rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [← sq, hg, mul_one, mul_inv_cancel]

theorem conePointOfSplitting_congr (φ : G.FirstExt ≃ₐ[K] G.T) {g₁ g₂ : G.Point K}
    (heq : g₁ = g₂) (h₁ : g₁ ^ 2 = 1) (h₂ : g₂ ^ 2 = 1) :
    conePointOfSplitting red φ g₁ h₁ = conePointOfSplitting red φ g₂ h₂ := by
  subst heq; rfl

theorem conePointOfSplitting_equivariant {φ : G.FirstExt ≃ₐ[K] G.T}
    (heq : RationalIso G.extAction G.tateAction φ)
    (h g : G.Point K) (hg : g ^ 2 = 1) :
    (conePointOfSplitting red φ (h * g * h⁻¹) (conj_sq_one hg)).1 =
    localAd h (conePointOfSplitting red φ g hg).1 := by
  set v := (conePointOfSplitting red φ g hg).1
  set hv := (conePointOfSplitting red φ g hg).2
  set g' := h * g * h⁻¹
  have hg' : g' ^ 2 = 1 := conj_sq_one hg
  have hlv : G.rsq (localAd h v) = 0 := by rw [localAd_sq, hv, map_zero]
  suffices hcone : coneEval (conePointOfSplitting red φ g' hg').1
      (conePointOfSplitting red φ g' hg').2 = coneEval (localAd h v) hlv by
    have hv_eq := congrArg (fun p : G.Cone →ₐ[K] K => (G.conePoints (R := K) p).val) hcone
    have hv1 : (G.conePoints (R := K)
        (coneEval (conePointOfSplitting red φ g' hg').1 (conePointOfSplitting red φ g' hg').2)).val =
        (conePointOfSplitting red φ g' hg').1.val.lin :=
      coneEval_vector (conePointOfSplitting red φ g' hg').1 (conePointOfSplitting red φ g' hg').2
    have hv2 : (G.conePoints (R := K) (coneEval (localAd h v) hlv)).val =
        (localAd h v).val.lin :=
      coneEval_vector (localAd h v) hlv
    exact Subtype.ext (Dual.ext (LinearMap.congr_fun (hv1.symm.trans (hv_eq.trans hv2))))
  apply AlgHom.ext
  intro x
  apply frobenius_inj K 2
  simp only [frobenius_def]
  rw [← map_pow, ← map_pow]
  have hx2 : x ^ 2 ∈ (G.coneAction red.smooth).firstInvariants :=
    (G.coneAction red.smooth).squares_le (Algebra.subset_adjoin ⟨x, rfl⟩)
  obtain ⟨a, ha⟩ := red.extEvaluation.surjective ⟨x ^ 2, hx2⟩
  have hx_eq : x ^ 2 = (red.extEvaluation a).val := (congrArg Subtype.val ha).symm
  rw [hx_eq, conePointOfSplitting_eval red φ g' hg' a,
    coneEval_translate red.smooth v hv h hlv rfl, AlgHom.comp_apply]
  have hext_act : (G.coneAction red.smooth).act h⁻¹ (red.extEvaluation a).val =
      (red.extEvaluation (G.extAction.act h⁻¹ a)).val := by
    have hcomp := (Direct.comparison red).comparison (Direct.maps red)
    obtain ⟨X, hX_eq, hX_iso⟩ := hcomp.cup
    have h1 := AlgebraAction.Equivariant.on_act hX_eq h⁻¹ (red.extEvaluation a)
    have h2 := AlgebraAction.Equivariant.on_act hX_iso.forward h⁻¹ a
    exact h1.trans (congrArg Subtype.val h2)
  rw [hext_act, conePointOfSplitting_eval red φ g hg (G.extAction.act h⁻¹ a)]
  have hphi_act : φ (G.extAction.act h⁻¹ a) = G.tateAction.act h⁻¹ (φ a) :=
    (AlgebraAction.Equivariant.on_act heq.forward h⁻¹ a).symm
  rw [hphi_act]
  have htate_act : (red.tateEvaluation (G.tateAction.act h⁻¹ (φ a))).val =
      (G.involutionAction red.smooth).act h⁻¹ (red.tateEvaluation (φ a)).val := by
    have hcomp := (Direct.comparison red).comparison (Direct.maps red)
    obtain ⟨Y, hY_eq, hY_iso⟩ := hcomp.tate
    have h1 := AlgebraAction.Equivariant.on_act hY_eq h⁻¹ (red.tateEvaluation (φ a))
    have h2 := AlgebraAction.Equivariant.on_act hY_iso.forward h⁻¹ (φ a)
    exact (congrArg Subtype.val h2.symm).trans h1.symm
  rw [htate_act]
  have hinv_tr : involutionEval g' hg' =
      (involutionEval g hg).comp ((G.involutionAction red.smooth).act h⁻¹) := by
    apply AlgHom.ext
    intro b
    obtain ⟨f, rfl⟩ := Inversion.restrict_surjective G.σ b
    rw [involutionEval_restrict, AlgHom.comp_apply, ← AlgebraAction.orbitAt_eval]
    have hpt := DFunLike.congr_fun (involution_orbit_test g hg red.smooth h) f
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at hpt
    rw [hpt]
    have hbase : base K g = g := by ext u; exact Algebra.algebraMap_self_apply _
    rw [hbase]
  rw [hinv_tr, AlgHom.comp_apply]

theorem conePointOfSplitting_fixed {φ : G.FirstExt ≃ₐ[K] G.T}
    (heq : RationalIso G.extAction G.tateAction φ)
    {g : G.Point K} (hg : g ^ 2 = 1) {h : G.Point K} (hh : h * g * h⁻¹ = g) :
    localAd h (conePointOfSplitting red φ g hg).1 = (conePointOfSplitting red φ g hg).1 := by
  have he := conePointOfSplitting_equivariant red heq h g hg
  rw [← he]
  congr 1
  exact Subtype.ext (by simp [hh])

omit [IsAlgClosed K] in
private theorem coneEval_congr {v₁ v₂ : G.lie} (h : v₁ = v₂) (h₁ : G.rsq v₁ = 0)
    (h₂ : G.rsq v₂ = 0) : coneEval v₁ h₁ = coneEval v₂ h₂ := by
  subst h; rfl

theorem splitting_eq_of_point_eq {F : G.Flag} {d : F.Data}
    {n : G.Point K} {hn : n ^ 2 = 1}
    (horb : (G.involutionAction red.smooth).OrbitRow (involutionEval n hn)
      red.tateEvaluation.toAlgHom F d.D)
    {φ₁ φ₂ : G.FirstExt ≃ₐ[K] G.T}
    (heq₁ : RationalIso G.extAction G.tateAction φ₁)
    (heq₂ : RationalIso G.extAction G.tateAction φ₂)
    (hpt : (conePointOfSplitting red φ₁ n hn).1 = (conePointOfSplitting red φ₂ n hn).1) :
    φ₁ = φ₂ := by
  apply AlgEquiv.ext
  intro a
  apply horb.algebra_embedding
  apply G.separating_of_smooth red.smooth
  intro g
  have h1 := DFunLike.congr_fun (involution_orbit_test n hn red.smooth g)
  have heval : ∀ φ : G.FirstExt ≃ₐ[K] G.T, RationalIso G.extAction G.tateAction φ →
      g.eval ((G.involutionAction red.smooth).pullOrbit (involutionEval n hn)
        red.tateEvaluation.toAlgHom (φ a)) =
      coneEval (localAd g (conePointOfSplitting red φ n hn).1)
        (by rw [localAd_sq, (conePointOfSplitting red φ n hn).2, map_zero])
        (red.extEvaluation a).val := by
    intro φ heq
    rw [AlgebraAction.pullOrbit_apply, AlgEquiv.coe_toAlgHom]
    obtain ⟨f, hf⟩ := Inversion.restrict_surjective G.σ (red.tateEvaluation (φ a)).val
    rw [← hf]
    have horb_f := h1 f
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at horb_f
    rw [horb_f]
    have hg2 : (g * n * g⁻¹) ^ 2 = 1 := conj_sq_one hn
    have hbase : base K n = n := by ext u; exact Algebra.algebraMap_self_apply _
    rw [hbase, ← involutionEval_restrict (g * n * g⁻¹) hg2 f, hf,
      ← conePointOfSplitting_eval red φ (g * n * g⁻¹) hg2 a]
    have he := conePointOfSplitting_equivariant red heq g n hn
    exact DFunLike.congr_fun (coneEval_congr he _ _) (red.extEvaluation a).val
  rw [heval φ₁ heq₁, heval φ₂ heq₂]
  exact DFunLike.congr_fun (coneEval_congr (congrArg (localAd g) hpt) _ _) (red.extEvaluation a).val

end InducedPointMap

/-! ### Part 4: Unconditional uniqueness of the Theorem A splitting `φ` -/

section SplittingUniqueness

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} (red : G.Reductive)

private theorem finset_sum_sq_char2 {ι R : Type*} [CommRing R] [CharP R 2]
    (s : Finset ι) (f : ι → R) :
    (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_sq_char2, ih, Finset.sum_insert ha]

private theorem sum_coeff {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private theorem comp_X_sq_coeff_four {R : Type*} [CommRing R] (P : R[X]) :
    (P.comp (X ^ 2)).coeff 4 = P.coeff 2 := by
  conv_lhs => rw [P.as_sum_support]
  rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ k : ℕ, ((Polynomial.monomial k (P.coeff k)).comp (X ^ 2)).coeff 4 =
      if k = 2 then P.coeff k else 0 := by
    intro k
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hk : k = 2
    · rw [ite_eq_left (by omega), ite_eq_left hk, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right hk, mul_zero]
  simp_rw [hterm]
  by_cases h2 : 2 ∈ P.support
  · rw [Finset.sum_eq_single 2]
    · rw [ite_eq_left rfl]
    · intro k _ hk; exact ite_eq_right hk
    · intro hnot; exact (hnot h2).elim
  · rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (fun h => h2 (by subst h; exact hk)))]
    exact (Polynomial.notMem_support_iff.mp h2).symm

/-- Over an algebraically closed char-2 field, if `IsSplitting G red φ`, then `Ad(u) (ψ_φ(n))`
has `η`-weight `-2` components equal to those of the cascade tangent `X`. -/
theorem splitting_weightNeg2_eq_X [IsAlgClosed K] {F : G.Flag} {d : F.Data}
    (p : d.RootGroups) (hstrong : p.Strong)
    (hdil : (p.curve hstrong).Dilates d) (hn : p.n ^ 2 = 1)
    {φ : G.FirstExt ≃ₐ[K] G.T} (hφ : IsSplitting G red φ) :
    let w := localAd (p.upperProduct 1) (conePointOfSplitting red φ p.n hn).1
    ∀ γ : F.P, d.degree γ = -2 →
      d.weightProj γ w = d.weightProj γ (p.curve hstrong).tangent := by
  intro w γ hγ_deg
  let c := p.curve hstrong
  let vX := c.tangent
  have hc1 : c.specialize 1 = p.upperProduct 1 * p.n * (p.upperProduct 1)⁻¹ := by
    rw [p.curve_at hstrong 1, hstrong.gauss, hstrong.upper_inv 1]
  have hc_inv : ∀ t : K, (c.specialize t) ^ 2 = 1 := fun t => by
    rw [sq]; nth_rw 1 [← c.specialize_inv t]; exact inv_mul_cancel _
  have hw_eq : (conePointOfSplitting red φ (c.specialize 1) (hc_inv 1)).1 = w := by
    dsimp only [w]
    rw [congrArg Subtype.val (conePointOfSplitting_congr red φ hc1 (hc_inv 1) (conj_sq_one hn))]
    exact conePointOfSplitting_equivariant red hφ.equivariant (p.upperProduct 1) p.n hn
  let S := d.adSplit.support w
  have hw_deg2 : ∑ μ ∈ S.filter (fun μ => d.degree μ = -2), d.weightProj μ w = vX := by
    apply G.lieBasis.ext_elem
    intro i
    rw [← G.coordLift_apply, ← G.coordLift_apply]
    apply frobenius_inj K 2
    simp only [frobenius_def]
    let a_i : G.FirstExt := G.extComparison.symm (Vertex.squareClass G.polyD i)
    have ha_deg : a_i ∈ G.FirstExtq 2 := by
      have hsq_deg : Vertex.squareClass G.polyD i ∈
          G.polyD.piece (MvPolynomial.homogeneousSubmodule G.Index K 2) := by
        refine ⟨⟨MvPolynomial.X i ^ 2, by rw [pow_two]; exact Vertex.d_square G.polyD _⟩, ?_, rfl⟩
        change MvPolynomial.X i ^ 2 ∈ MvPolynomial.homogeneousSubmodule G.Index K 2
        rw [sq]
        exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X K i)
          (MvPolynomial.isHomogeneous_X K i)
      have ha_bar : a_i = G.barExt (G.comparison.symm (Vertex.squareClass G.polyD i)) := by
        apply G.extComparison.injective
        simp only [a_i, AffineGroup.extComparison, AlgEquiv.trans_apply,
          AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
      rw [ha_bar, G.barExt_mem_iff, ← G.comparison_mem_iff, AlgEquiv.apply_symm_apply]
      exact hsq_deg
    let P : K[X] := c.evaluate (φ a_i)
    have hP_coeff2 : P.coeff 2 = (vX.val.lin (G.coordLift i)) ^ 2 := by
      have hF2 : φ a_i ∈ G.F 2 := hφ.mem_F ha_deg
      obtain ⟨b, hb_pow, hb_cls⟩ := Symbol.mem_F.mp hF2
      have hP_eq : P = c.family b.val := by
        dsimp only [P]; rw [← hb_cls]; rfl
      rw [hP_eq]
      have hvel := c.evalH_initial red.smooth b hb_pow
      rw [← hvel]
      have hsym : G.barExt (G.initialClass red.smooth b hb_pow) = a_i := by
        rw [← red.orderSumSymbol_initial b hb_pow]
        have hrep : G.orderRepresentative b hb_pow =
            G.orderTerm (2 : ℤ) (φ a_i) ((G.orderAt_nat 2).symm ▸ hF2) :=
          G.orderTerm_congr hb_cls
        rw [hrep]
        exact hφ.symbol_apply ha_deg
      have hcv : c.coneVelocity (G.evalH (G.initialClass red.smooth b hb_pow)) =
          c.polyEv (Vertex.squareClass G.polyD i) := by
        rw [G.evalH_compare]
        have hcomp : G.comparison (G.initialClass red.smooth b hb_pow) =
            Vertex.squareClass G.polyD i := by
          have := congrArg G.extComparison hsym
          simpa only [a_i, AffineGroup.extComparison, AlgEquiv.trans_apply,
            AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply] using this
        rw [hcomp]; rfl
      rw [hcv, c.polyEv_square i]
      congr 1
      exact (c.tangent_apply (G.coordLift i)).symm
    have hP_eval : ∀ t : K, P.eval t =
        ((conePointOfSplitting red φ (c.specialize t) (hc_inv t)).1.val.lin (G.coordLift i)) ^ 2 := by
      intro t
      obtain ⟨b, hb⟩ := Symbol.cls_surjective G.σ.toRingHom (φ a_i)
      have h1 : P.eval t = (c.specialize t).eval b.val := by
        dsimp only [P]
        rw [← hb]
        change (c.family b.val).eval t = _
        exact (c.specialize_eval t b.val).symm
      rw [h1, ← involutionEval_restrict (c.specialize t) (hc_inv t) b.val]
      have h2 : (red.tateEvaluation (Symbol.cls G.σ.toRingHom b)).val =
          Inversion.restrict G.σ b.val := red.tateEvaluation_fixed b
      rw [← h2, hb, ← conePointOfSplitting_eval red φ (c.specialize t) (hc_inv t) a_i]
      have h3 : (red.extEvaluation a_i).val = G.polyD.restrict (MvPolynomial.X i ^ 2) :=
        red.extEvaluation_cycle ⟨MvPolynomial.X i ^ 2, by rw [pow_two]; exact Vertex.d_square G.polyD _⟩
      rw [h3, coneEval_poly, map_pow]
      congr 1
      rw [Restricted.atVector_X]
      exact (G.coordLift_apply _ i).symm
    let M : ℕ := S.sup (fun μ => (d.degree μ).toNat) + 4
    have hM_ge : ∀ μ ∈ S, 0 ≤ 2 * (M : ℤ) - 2 * d.degree μ := fun μ hμ => by
      have hle : (d.degree μ).toNat ≤ S.sup (fun μ => (d.degree μ).toNat) :=
        Finset.le_sup (f := fun μ => (d.degree μ).toNat) hμ
      omega
    let Q_L : K[X] := ∑ μ ∈ S,
      Polynomial.monomial (2 * (M : ℤ) - 2 * d.degree μ).toNat
        (((d.weightProj μ w).val.lin (G.coordLift i)) ^ 2)
    let Q_R : K[X] := X ^ (2 * M) * P.comp (X ^ 2)
    have hQ_eq : Q_L = Q_R := by
      apply poly_units_ext
      intro z
      have hcz2 : c.specialize ((z : K) ^ 2) =
          (F.T.τ (cocharacter d.η z))⁻¹ * c.specialize 1 * F.T.τ (cocharacter d.η z) := by
        simpa only [mul_one] using (hdil z 1).symm
      have hψz : (conePointOfSplitting red φ (c.specialize ((z : K) ^ 2)) (hc_inv _)).1 =
          localAd (F.T.τ (cocharacter d.η z))⁻¹ w := by
        have h1 := conePointOfSplitting_equivariant red hφ.equivariant
          (F.T.τ (cocharacter d.η z))⁻¹ (c.specialize 1) (hc_inv 1)
        rw [hw_eq] at h1
        have hcz2' : c.specialize ((z : K) ^ 2) =
            (F.T.τ (cocharacter d.η z))⁻¹ * c.specialize 1 * ((F.T.τ (cocharacter d.η z))⁻¹)⁻¹ := by
          rw [inv_inv]; exact hcz2
        rw [congrArg Subtype.val (conePointOfSplitting_congr red φ hcz2' (hc_inv _)
          (conj_sq_one (hc_inv 1)))]
        exact h1
      have hQR : Q_R.eval (z : K) =
          (z : K) ^ (2 * M) *
            ((localAd (F.T.τ (cocharacter d.η z))⁻¹ w).val.lin (G.coordLift i)) ^ 2 := by
        dsimp only [Q_R]
        rw [eval_mul, eval_pow, eval_X, eval_comp, eval_pow, eval_X, hP_eval, hψz]
      have hQL : Q_L.eval (z : K) =
          (z : K) ^ (2 * M) *
            ((localAd (F.T.τ (cocharacter d.η z))⁻¹ w).val.lin (G.coordLift i)) ^ 2 := by
        have hdecomp : localAd (F.T.τ (cocharacter d.η z))⁻¹ w =
            ∑ μ ∈ S, (↑(z ^ (-d.degree μ)) : K) • d.weightProj μ w := by
          conv_lhs => rw [← d.adSplit.sum_proj w, map_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hwμ := d.adEig.mp (d.adSplit.weight_proj μ w)
          rw [← map_inv, hwμ, character_inv, character_pair, zpow_neg]
          rfl
        have hlin : (localAd (F.T.τ (cocharacter d.η z))⁻¹ w).val.lin (G.coordLift i) =
            ∑ μ ∈ S, (↑(z ^ (-d.degree μ)) : K) * (d.weightProj μ w).val.lin (G.coordLift i) := by
          rw [hdecomp]
          change (G.jetCovector (G.coordLift i)) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
        rw [hlin, finset_sum_sq_char2, Finset.mul_sum]
        dsimp only [Q_L]
        rw [show eval (z : K) _ = Polynomial.evalRingHom (z : K) _ from rfl, map_sum]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        change eval (z : K) _ = _
        rw [eval_monomial, mul_pow, ← mul_assoc,
          mul_comm _ (((d.weightProj μ w).val.lin (G.coordLift i)) ^ 2)]
        have hzpow : (z : K) ^ (2 * (M : ℤ) - 2 * d.degree μ).toNat =
            (z : K) ^ (2 * M) * (↑(z ^ (-d.degree μ)) : K) ^ 2 := by
          have hz_eq : z ^ (2 * (M : ℤ) - 2 * d.degree μ).toNat =
              z ^ (2 * M) * (z ^ (-d.degree μ)) ^ 2 := by
            rw [← zpow_natCast z, Int.toNat_of_nonneg (hM_ge μ hμ), ← zpow_natCast z (2 * M),
              ← zpow_natCast (z ^ (-d.degree μ)) 2, ← zpow_mul, ← zpow_add]
            congr 1; push_cast; ring
          have hv := congrArg (fun u : Kˣ => (u : K)) hz_eq
          simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using hv
        rw [hzpow, mul_comm]
      exact hQL.trans hQR.symm
    have hcoeff := congrArg (fun q : K[X] => q.coeff (2 * M + 4)) hQ_eq
    have hR_c : Q_R.coeff (2 * M + 4) = P.coeff 2 := by
      dsimp only [Q_R]
      rw [show 2 * M + 4 = 4 + 2 * M by omega, Polynomial.coeff_X_pow_mul, comp_X_sq_coeff_four]
    have hL_c : Q_L.coeff (2 * M + 4) =
        ((∑ μ ∈ S.filter (fun μ => d.degree μ = -2), d.weightProj μ w).val.lin (G.coordLift i)) ^ 2 := by
      have hlin : (∑ μ ∈ S.filter (fun μ => d.degree μ = -2), d.weightProj μ w).val.lin (G.coordLift i) =
          ∑ μ ∈ S.filter (fun μ => d.degree μ = -2), (d.weightProj μ w).val.lin (G.coordLift i) := by
        change (G.jetCovector (G.coordLift i)) _ = _
        rw [map_sum]; rfl
      rw [hlin, finset_sum_sq_char2]
      dsimp only [Q_L]
      rw [sum_coeff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      have hiff : (2 * (M : ℤ) - 2 * d.degree μ).toNat = 2 * M + 4 ↔ d.degree μ = -2 := by
        have hnn := hM_ge μ hμ
        omega
      by_cases h : d.degree μ = -2
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun he => h (hiff.mp he)), ite_eq_right h]
    rw [hL_c, hR_c, hP_coeff2] at hcoeff
    exact hcoeff
  have hproj := congrArg (d.weightProj γ) hw_deg2
  rw [map_sum] at hproj
  by_cases hγS : γ ∈ S.filter (fun μ => d.degree μ = -2)
  · rw [Finset.sum_eq_single γ] at hproj
    · rw [← adSplit_proj_eq γ w, d.weightProj_same (d.adEig.mp (d.adSplit.weight_proj γ w)),
        adSplit_proj_eq] at hproj
      exact hproj
    · intro μ _ hμγ
      exact d.weightProj_other hμγ.symm (d.adEig.mp (d.adSplit.weight_proj μ w))
    · intro hnot; exact (hnot hγS).elim
  · have hγ_notS : γ ∉ S := fun h => hγS (Finset.mem_filter.mpr ⟨h, hγ_deg⟩)
    rw [weightProj_eq_zero_of_not_mem_support w hγ_notS]
    have h0 : ∑ μ ∈ S.filter (fun μ => d.degree μ = -2), d.weightProj γ (d.weightProj μ w) = 0 :=
      Finset.sum_eq_zero fun μ hμ =>
        d.weightProj_other (fun h => hγS (by subst h; exact hμ)) (d.adEig.mp (d.adSplit.weight_proj μ w))
    rw [h0] at hproj
    exact hproj

/-- Uniqueness of the Theorem A splitting `φ` over an algebraically closed char-2 field. -/
theorem IsSplitting.unique_algClosed [IsAlgClosed K]
    {φ₁ φ₂ : G.FirstExt ≃ₐ[K] G.T}
    (h₁ : IsSplitting G red φ₁) (h₂ : IsSplitting G red φ₂) : φ₁ = φ₂ := by
  let := red.domain
  obtain ⟨r, ⟨p0⟩⟩ := G.scheme_pair_exists red
  let F := p0.flag red
  obtain ⟨d⟩ := p0.has_data red
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  let hstrong := hs.support.strong p
  obtain ⟨hn_eq, _, _⟩ := rc.realizes he
  have hex : d.Expansion := p.expansion (hs.longest hrank.central)
  have hw : d.InvolutiveLongest := (hs.longestRepresentative hrank.central).involutive
  have hdil : (p.curve hstrong).Dilates d := hstrong.dilates (hs.lattice hrank.central) hw
  have hn2 : p.n * p.n = 1 := by nth_rw 1 [← hstrong.n_inv]; exact inv_mul_cancel _
  have hn : p.n ^ 2 = 1 := by rw [sq]; exact hn2
  have himp : F.Implements p.n d.w₀.toLinearMap := hs.longest hrank.central
  obtain ⟨hn_rc, _, _, horb_ext⟩ := (d.orbits red).manuscript rc
  have hpt : (conePointOfSplitting red φ₁ p.n hn).1 = (conePointOfSplitting red φ₂ p.n hn).1 := by
    apply rigidity_at_n red hs.support hnod hrank hex hw p hn2 himp
      (conePointOfSplitting red φ₁ p.n hn).2 (conePointOfSplitting red φ₂ p.n hn).2
      (fun g hg => conePointOfSplitting_fixed red h₁.equivariant hn hg)
      (fun g hg => conePointOfSplitting_fixed red h₂.equivariant hn hg)
    intro γ _ hdeg
    rw [splitting_weightNeg2_eq_X red p hstrong hdil hn h₁ γ hdeg,
      splitting_weightNeg2_eq_X red p hstrong hdil hn h₂ γ hdeg]
  have hpt_rc : (conePointOfSplitting red φ₁ rc.n hn_rc).1 =
      (conePointOfSplitting red φ₂ rc.n hn_rc).1 := by
    have h := hpt
    simp only [hn_eq] at h
    exact h
  exact splitting_eq_of_point_eq red horb_ext.group h₁.equivariant h₂.equivariant hpt_rc

/-- **Unconditional uniqueness of the Theorem A splitting `φ` over EVERY characteristic-two
field `K`** (algebraically closed, perfect, or imperfect). -/
theorem IsSplitting.unique {φ₁ φ₂ : G.FirstExt ≃ₐ[K] G.T}
    (h₁ : IsSplitting G red φ₁) (h₂ : IsSplitting G red φ₂) : φ₁ = φ₂ :=
  IsSplitting.unique_of_extend (AlgebraicClosure K)
    (fun _ _ ha hb => IsSplitting.unique_algClosed (red.extendField (AlgebraicClosure K)) ha hb)
    h₁ h₂

end SplittingUniqueness

end
end CharTwo.Extension.Rigidity

#print axioms CharTwo.Extension.Rigidity.Root.n_conj_plus
#print axioms CharTwo.Extension.Rigidity.Root.q_symm
#print axioms CharTwo.Extension.Rigidity.Parameter.unique_up_to_scale
#print axioms CharTwo.Extension.Rigidity.Root.exists_n_compatible
#print axioms CharTwo.Extension.Rigidity.Root.n_compatible_unique
#print axioms CharTwo.Extension.Rigidity.Root.n_compatible_conj_eq
#print axioms CharTwo.Extension.Rigidity.lem_rigid_at_n
#print axioms CharTwo.Extension.Rigidity.rigidity_at_n
#print axioms CharTwo.Extension.Rigidity.IsSplitting.unique_algClosed
#print axioms CharTwo.Extension.Rigidity.IsSplitting.unique
