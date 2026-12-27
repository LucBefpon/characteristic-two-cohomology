import CanonicalOrbitPolynomial

/-!
# Recovering polynomial coefficients from the graded local dual

To read coefficient b, put the complementary monomial in the numerator.
Raising the denominator makes this independent of the chosen exponent box.
An upper bound on the degrees of each individual input gives finite support.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
set_option autoImplicit false
open MvPolynomial
open CharTwo.Canonical.Ambient (parameters parameters_eval paramInternal wt_const)
open PhaseTwo.ManuscriptVolume (Dilated)
open CharTwo.Vertex (block block_mem)

variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    {U : IndexedAlgebra K R ℤ} {r : σ → R}
    {d n m l : ℕ} {j k q : ℤ} {x a : R}

variable {b c : σ →₀ ℕ}

omit [Fintype σ] in
theorem monomial_add (r : σ → R) (b c : σ →₀ ℕ) :
    aeval r (monomial (b+c) (1:K)) =
    aeval r (monomial b (1:K)) * aeval r (monomial c (1:K)) := by
  rw [← map_mul,monomial_mul_monomial,one_mul]

theorem choose_corner (a : σ →₀ ℕ) :
    a+(corner σ (Finsupp.degree a+1)-a) = corner σ (Finsupp.degree a+1) :=
  add_tsub_cancel_of_le (corner_le fun i => Nat.lt_succ_of_le (Finsupp.le_degree i a))

variable [IsNoetherianRing R] (M : Residues U r Finset.univ d n)
    (L : Internal U) (hs : Vertex.Free.System K (Degree U) d r)

omit [IsNoetherianRing R] in
theorem common_corner (hm : 0 < m) (h : b+c = corner σ m) (l : ℕ) :
    b+(block Finset.univ l+c) = corner σ (m+l) := by
  ext i
  have he := DFunLike.congr_fun h i
  rw [Finsupp.add_apply,corner_apply] at he
  rw [Finsupp.add_apply,Finsupp.add_apply,block_mem (Finset.mem_univ _),corner_apply]
  omega

theorem raise_corner (hm : 0 < m) (c : σ →₀ ℕ) (x : R) (l : ℕ) (j : ℤ) :
    fraction M L hs (m+l) j (aeval r (monomial (block Finset.univ l+c) (1:K))*x) =
      fraction M L hs m j (aeval r (monomial c (1:K))*x) := by
  have he : aeval r (monomial (block Finset.univ l) (1:K)) = (∏ i, r i)^l := by
    induction l with
    | zero => rw [Vertex.block_zero,monomial_zero',map_one,map_one,pow_zero]
    | succ l ih =>
      rw [Vertex.block_add,monomial_add,ih,pow_succ,← prod_eq_monomial (K := K)]
  rw [monomial_add,he,mul_assoc,fraction_push M L hs j hm]

theorem compare_corner {u : σ →₀ ℕ} (hm : 0 < m) (h : b+c = corner σ m)
    (hl : 0 < l) (h' : b+u = corner σ l) (j : ℤ) (x : R) :
    fraction M L hs m j (aeval r (monomial c (1:K))*x) =
      fraction M L hs l j (aeval r (monomial u (1:K))*x) := by
  have he := common_corner hm h l
  rw [Nat.add_comm m l] at he
  have he' := add_left_cancel (he.trans (common_corner hl h' m).symm)
  rw [← raise_corner M L hs hm c x l j,← raise_corner M L hs hl u x m j,
    Nat.add_comm m l,he']

def recoverCoeff (w : Omega U n j) (b : σ →₀ ℕ) : R →ₗ[K] K :=
  w.comp ((fraction M L hs (Finsupp.degree b+1) (-j)).comp
    (LinearMap.mulLeft K (aeval r (monomial (corner σ (Finsupp.degree b+1)-b) (1:K)))))

theorem recoverCoeff_eq (w : Omega U n j) (x : R) (hm : 0 < m) (h : b+c = corner σ m) :
    recoverCoeff M L hs w b x =
      w (fraction M L hs m (-j) (aeval r (monomial c (1:K))*x)) :=
  congrArg w (compare_corner M L hs (Nat.succ_pos _) (choose_corner b) hm h _ _)

/-- Coefficient b only sees one input degree. -/
theorem recoverCoeff_proj (w : Omega U n j) (b : σ →₀ ℕ) (x : R) :
    recoverCoeff M L hs w b x = recoverCoeff M L hs w b
      (L.proj ((d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-j)) x) := by
  let m := Finsupp.degree b+1
  let c := corner σ m-b
  have h : b+c = corner σ m := choose_corner b
  have hm : 0 < m := Nat.succ_pos _
  have hd := complement_degree M.card hm h d
  have hc := PhaseTwo.ManuscriptVolume.monomial_degree L hs.degree c
  rw [Nat.cast_mul] at hc
  rw [recoverCoeff_eq M L hs w x hm h,recoverCoeff_eq M L hs w _ hm h,
    ← fraction_proj M L hs m (-j) (aeval r (monomial c (1:K))*x),L.times hc,
    show -j+shift d m n-(d:ℤ)*Finsupp.degree c =
      (d:ℤ)*Finsupp.degree b + ((d:ℤ)*n-j) by omega]

theorem recoverCoeff_finite (w : Omega U n j) (x : R) :
    {b : σ →₀ ℕ | recoverCoeff M L hs w b x ≠ 0}.Finite := by
  obtain ⟨N,hN⟩ := L.upper x
  apply (Finsupp.finite_of_degree_le (σ := σ) ((N:ℤ)-((d:ℤ)*n-j)).toNat).subset
  intro b hb
  change Finsupp.degree b ≤ _
  have hp : ((Finsupp.degree b:ℕ):ℤ) ≤ (d:ℤ)*Finsupp.degree b := by
    exact_mod_cast Nat.le_mul_of_pos_left (Finsupp.degree b) hs.pos
  by_contra hn
  change recoverCoeff M L hs w b x ≠ 0 at hb
  exact hb (by rw [recoverCoeff_proj,hN _ (by omega),map_zero])

def recover (w : Omega U n j) : R →ₗ[K] MvPolynomial σ K where
  toFun x := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset (recoverCoeff_finite M L hs w x).toFinset
      (fun b => recoverCoeff M L hs w b x)
      (fun _ h => (recoverCoeff_finite M L hs w x).mem_toFinset.mpr h))
  map_add' x y := by
    apply MvPolynomial.ext
    intro b
    exact map_add (recoverCoeff M L hs w b) x y
  map_smul' u x := by
    apply MvPolynomial.ext
    intro b
    exact map_smul (recoverCoeff M L hs w b) u x

theorem recover_coeff (w : Omega U n j) (x : R) (b : σ →₀ ℕ) :
    (recover M L hs w x).coeff b = recoverCoeff M L hs w b x := rfl

theorem recover_corner (w : Omega U n j) (x : R) (hm : 0 < m) :
    (recover M L hs w x).coeff (corner σ m) = w (fraction M L hs m (-j) x) := by
  rw [recover_coeff,recoverCoeff_eq M L hs w x hm (add_zero _),
    monomial_zero',map_one,map_one,one_mul]

theorem recover_degree (w : Omega U n j) (hx : x ∈ U.space k) :
    recover M L hs w x ∈ (parameters K σ d).space (k-((d:ℤ)*n-j)) := by
  intro b hb
  rw [wt_const,Nat.cast_mul]
  rw [recover_coeff,recoverCoeff_proj,L.on_pure hx] at hb
  split at hb
  · omega
  exact (hb (map_zero _)).elim


theorem recover_variable (w : Omega U n j) (i : σ) (x : R) :
    recover M L hs w (r i*x) = X i*recover M L hs w x := by
  classical
  apply MvPolynomial.ext
  intro b
  let m := Finsupp.degree b+1
  let c := corner σ m-b
  have hm : 0 < m := Nat.succ_pos _
  have h : b+c = corner σ m := choose_corner b
  have hv : aeval r (monomial c (1:K)) * (r i*x) =
      aeval r (monomial (Finsupp.single i 1+c) (1:K))*x := by
    rw [monomial_add,show monomial (Finsupp.single i 1) (1:K) = X i from rfl,
      aeval_X,mul_assoc,mul_left_comm]
  rw [recover_coeff,recoverCoeff_eq M L hs w _ hm h,hv,coeff_X_mul']
  split
  · next hi =>
      have hu : Finsupp.single i 1 ≤ b :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      have he : b-Finsupp.single i 1 + (Finsupp.single i 1+c) = corner σ m := by
        rw [← add_assoc,tsub_add_cancel_of_le hu,h]
      rw [recover_coeff,recoverCoeff_eq M L hs w _ hm he]
  next hi =>
    have hz : b i = 0 := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)
    have hv' := DFunLike.congr_fun h i
    rw [Finsupp.add_apply,hz,zero_add,corner_apply] at hv'
    have hu : Finsupp.single i m ≤ Finsupp.single i 1+c := by
      rw [Finsupp.single_le_iff,Finsupp.add_apply,Finsupp.single_eq_same,hv']
      omega
    obtain ⟨t,ht⟩ := exists_add_of_le hu
    rw [ht,monomial_add,← X_pow_eq_monomial,map_pow,aeval_X]
    rw [fraction_kill M L hs _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ (generator_mem (fun i => r i ^ m) (Finset.mem_univ i)))),map_zero]

theorem recover_polynomial (w : Omega U n j) (p : MvPolynomial σ K) (x : R) :
    recover M L hs w (aeval r p*x) = p*recover M L hs w x := by
  induction p using MvPolynomial.induction_on with
  | C u => rw [aeval_C,← Algebra.smul_def,map_smul,smul_eq_C_mul]
  | add p q hp hq => rw [map_add,add_mul,map_add,hp,hq,add_mul]
  | mul_X p i hp =>
    rw [map_mul (aeval r),aeval_X,mul_comm (aeval r p),mul_assoc,recover_variable,hp,
      mul_comm p (X i),mul_assoc]


variable [Algebra (MvPolynomial σ K) R]
    (hr : ∀ p, algebraMap (MvPolynomial σ K) R p = aeval r p)

/-- The recovered map is linear over the actual parameter ring. -/
def dual (w : Omega U n j) : R →ₗ[MvPolynomial σ K] MvPolynomial σ K where
  toFun := recover M L hs w
  map_add' := map_add _
  map_smul' p x := by
    change recover M L hs w (p • x) = p * recover M L hs w x
    rw [Algebra.smul_def,hr,recover_polynomial]

include hr in
theorem dual_apply (w : Omega U n j) (x : R) :
    dual M L hs hr w x = recover M L hs w x := rfl

include hr in
theorem dual_iff {w : Omega U n j} {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K} :
    dual M L hs hr w = f ↔ ∀ m : ℕ, 0 < m → ∀ x,
      w (fraction M L hs m (-j) x) = (f x).coeff (corner σ m) := by
  constructor
  · rintro rfl m hm x
    exact (recover_corner M L hs w x hm).symm
  intro h
  apply LinearMap.ext
  intro x
  apply MvPolynomial.ext
  intro b
  let m := Finsupp.degree b+1
  let c := corner σ m-b
  have hm : 0 < m := Nat.succ_pos _
  have hc : b+c = corner σ m := choose_corner b
  rw [dual_apply,recover_coeff,recoverCoeff_eq M L hs w x hm hc,h m hm,
    eval_mul hr,← hc,add_comm b c,coeff_monomial_mul,one_mul]

theorem dual_injective (j : ℤ) :
    Function.Injective (dual M L hs hr (j := j)) := by
  intro w v he
  apply LinearMap.ext
  intro z
  obtain ⟨m,hm,x,rfl⟩ := fraction_onto M L hs z 1
  rw [(dual_iff M L hs hr).mp he m hm x]
  exact recover_corner M L hs v x hm

theorem dual_mul (w : Omega U n j) (a : U.space k) (x : R) :
    dual M L hs hr (omegaMul a w) x = dual M L hs hr w (a.val*x) := by
  apply MvPolynomial.ext
  intro b
  rw [dual_apply,dual_apply,recover_coeff,recover_coeff,
    recoverCoeff_eq M L hs _ _ (Nat.succ_pos _) (choose_corner b),
    recoverCoeff_eq M L hs _ _ (Nat.succ_pos _) (choose_corner b)]
  unfold omegaMul
  rw [LinearMap.comp_apply,fraction_mul,mul_left_comm]

end CanonicalOrbit
