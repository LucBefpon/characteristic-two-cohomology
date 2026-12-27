import CanonicalOrbitLocal
import CharTwo.VertexDualPair
import CharTwo.VertexDualityParameters
import PhaseTwo.ManuscriptVolumeCanonical

/-!
# The finite polynomial dual gives residue functionals

For a functional lowering parameter degree by q, the value on x divided
by the m-th power of the parameter product is the coefficient with all
exponents m-1 in f(x). Pass from the ordinary dilation test on the full
polynomial dual to this degreewise formula.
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

variable {α : Kˣ → R ≃ₐ[K] R} (L : Internal U)
    (hs : Vertex.Free.System K (Degree U) d r)
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)

omit [Fintype σ] in
include L hs in
theorem eval_reflect {p : MvPolynomial σ K} (h : aeval r p ∈ U.space j) :
    p ∈ (parameters K σ d).space j := by
  let G := paramInternal K σ d
  have he : aeval r (G.proj j p) = L.proj j (aeval r p) := by
    obtain ⟨T,hT⟩ := G.decompose p
    rw [← hT,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [G.on_pure (G.homogeneous _ _),
      L.on_pure (parameters_eval U (G.homogeneous i p) hs.degree)]
    split
    · rfl
    exact map_zero _
  rw [L.fixed h] at he
  exact (hs.injective he) ▸ G.homogeneous j p

variable [Algebra (MvPolynomial σ K) R] [IsScalarTower K (MvPolynomial σ K) R]
    (hr : ∀ p, algebraMap (MvPolynomial σ K) R p = aeval r p)
    {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}

omit [Fintype σ] in
include L hs hα hr in
theorem dilated_degree : Dilated α k f ↔
    ∀ i x, x ∈ U.space i → f x ∈ (parameters K σ d).space (i-k) := by
  constructor
  · intro hf i x hx
    apply eval_reflect L hs
    apply (hα _ _).mpr
    intro c
    have he := hf c x
    rw [(hα i x).mp hx c,LinearMap.map_smul_of_tower,hr,hr,map_smul] at he
    apply smul_right_injective R (c^k).ne_zero
    dsimp only
    rw [← he,smul_smul,← Units.val_mul,← zpow_add,add_sub_cancel]
  intro hg c x
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx := L.homogeneous i x
  have hy := parameters_eval U (hg i _ hx) hs.degree
  rw [(hα i _).mp hx c,LinearMap.map_smul_of_tower,hr,hr,map_smul,
    (hα _ _).mp hy c,smul_smul,← Units.val_mul,← zpow_add,add_sub_cancel]

omit [Fintype σ] [IsScalarTower K (MvPolynomial σ K) R] in
include hr in
theorem eval_mul (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K)
    (p : MvPolynomial σ K) (x : R) : f (aeval r p*x) = p*f x := by
  rw [← hr,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem corner_step (σ : Type) [Fintype σ] (hm : 0 < m) :
    corner σ (m+1) = block Finset.univ 1 + corner σ m := by
  ext i
  rw [corner_apply,Finsupp.add_apply,block_mem (Finset.mem_univ _),corner_apply]
  omega

def topCoeff (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (m : ℕ) : R →ₗ[K] K where
  toFun x := (f x).coeff (corner σ m)
  map_add' x y := by rw [map_add];rfl
  map_smul' c x := by rw [LinearMap.map_smul_of_tower,coeff_smul];rfl

theorem topCoeff_apply (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (m : ℕ) (x : R) :
    topCoeff f m x = (f x).coeff (corner σ m) := rfl

include hr in
theorem topCoeff_step (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (m : ℕ)
    (hm : 0 < m) (x : R) : topCoeff f (m+1) ((∏ i, r i)*x) = topCoeff f m x := by
  rw [topCoeff_apply,topCoeff_apply,prod_eq_monomial (K := K),eval_mul hr,
    corner_step σ hm,coeff_monomial_mul,one_mul]

include hr in
theorem topCoeff_kill (f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K) (m : ℕ)
    (hm : 0 < m) (x : R) (h : x ∈ powerIdeal r Finset.univ m) : topCoeff f m x = 0 := by
  classical
  obtain ⟨a,rfl⟩ := generated_sum (r := fun i => r i^m) h
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hn : ¬ Finsupp.single i m ≤ corner σ m := by
    rw [Finsupp.single_le_iff,corner_apply]
    omega
  have he : r i^m = aeval r (X i^m : MvPolynomial σ K) := by rw [map_pow,aeval_X]
  rw [topCoeff_apply,he,eval_mul hr,X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right hn]

include L hs hα hr in
theorem topCoeff_proj (hn : (Finset.univ : Finset σ).card = n)
    (hf : Dilated α ((d:ℤ)*n-j) f) (m : ℕ) (hm : 0 < m) (x : R) :
    topCoeff f m (L.proj (-j+shift d m n) x) = topCoeff f m x := by
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [L.on_pure (L.homogeneous i x)]
  split
  · rfl
  next h =>
    rw [map_zero,eq_comm,topCoeff_apply]
    by_contra hne
    have he := (dilated_degree L hs hα hr).mp hf i _ (L.homogeneous i x) (corner σ m) hne
    rw [wt_const,Nat.cast_mul] at he
    have hc := complement_degree hn hm (show corner σ m + 0 = corner σ m from add_zero _) d
    rw [map_zero,Nat.cast_zero,mul_zero,add_zero] at hc
    omega

include hα hr in
theorem from_dual [IsNoetherianRing R] (M : Residues U r Finset.univ d n)
    (hf : Dilated α ((d:ℤ)*n-j) f) :
    ∃ w : Omega U n j, ∀ m : ℕ, 0 < m → ∀ x,
      w (fraction M L hs m (-j) x) = (f x).coeff (corner σ m) :=
  realize M L hs (F := topCoeff f) (topCoeff_step hr f) (topCoeff_kill hr f)
    (topCoeff_proj L hs hα hr M.card hf)

end CanonicalOrbit
