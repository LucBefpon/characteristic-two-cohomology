import CanonicalOrbitInverse
import CharTwo.SymbolCanonicalGlobal

/-!
# Graded finite duality and the multiplication generator

The degree j piece is the subspace of the full polynomial dual lowering
degrees by d n - j. The isomorphism is specified by evaluation on every
fraction, and it intertwines multiplication. The last two theorems use
the actual Shift and CanonicalForm from the orbit proposition.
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

open CharTwo.Vertex.Injective
open PhaseTwo.ManuscriptVolume (CanonicalForm Shift)
variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]
    {U : IndexedAlgebra K R ℤ} {r : σ → R}
    {d n m l : ℕ} {j k q : ℤ} {x a : R}

variable {α : Kˣ → R ≃ₐ[K] R}
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)

section Parameter
variable [Algebra (MvPolynomial σ K) R] [IsScalarTower K (MvPolynomial σ K) R]
    (hr : ∀ p, algebraMap (MvPolynomial σ K) R p = aeval r p)
    {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}

omit [Fintype σ] in
theorem scalar_eval (c : K) (p : MvPolynomial σ K) :
    algebraMap (MvPolynomial σ K) R (c • p) = c • algebraMap (MvPolynomial σ K) R p :=
  map_smul (IsScalarTower.toAlgHom K (MvPolynomial σ K) R) c p

def part (σ : Type) (α : Kˣ → R ≃ₐ[K] R)
    [Algebra (MvPolynomial σ K) R] [IsScalarTower K (MvPolynomial σ K) R] (q : ℤ) :
    Submodule K (R →ₗ[MvPolynomial σ K] MvPolynomial σ K) where
  carrier := {f | Dilated α q f}
  zero_mem' := by
    intro c x
    simp only [LinearMap.zero_apply,map_zero,smul_zero]
  add_mem' := by
    intro f g hf hg c x
    simp only [LinearMap.add_apply,map_add,hf c x,hg c x,smul_add]
  smul_mem' := by
    intro z f hf c x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,scalar_eval,scalar_eval,map_smul,
      hf c x,smul_comm]

variable [IsNoetherianRing R] (M : Residues U r Finset.univ d n)
    (L : Internal U) (hs : Vertex.Free.System K (Degree U) d r)

include hα in
theorem dual_degree (w : Omega U n j) :
    Dilated α ((d:ℤ)*n-j) (dual M L hs hr w) :=
  (dilated_degree L hs hα hr).mpr (fun _ _ hx => recover_degree M L hs w hx)

def dualLinear (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    (j : ℤ) : Omega U n j →ₗ[K] part σ α ((d:ℤ)*n-j) where
  toFun w := ⟨dual M L hs hr w,dual_degree hα hr M L hs w⟩
  map_add' w v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply MvPolynomial.ext
    intro b
    rfl
  map_smul' t w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply MvPolynomial.ext
    intro b
    rfl

include hα in
theorem dual_bijective (j : ℤ) : Function.Bijective (dualLinear hr M L hs hα j) := by
  constructor
  · intro w v he
    exact dual_injective M L hs hr j (congrArg Subtype.val he)
  intro f
  obtain ⟨w,hw⟩ := from_dual L hs hα hr M f.property
  exact ⟨w,Subtype.ext ((dual_iff M L hs hr).mpr hw)⟩

/-- Canonical comparison at every integer degree. -/
def pieceEquiv (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    (j : ℤ) : Omega U n j ≃ₗ[K] part σ α ((d:ℤ)*n-j) :=
  LinearEquiv.ofBijective _ (dual_bijective hα hr M L hs j)

include hα in
theorem pieceEquiv_spec (w : Omega U n j) (hm : 0 < m) (x : R) :
    ((pieceEquiv hr M L hs hα j w).val x).coeff (corner σ m) =
      w (fraction M L hs m (-j) x) := recover_corner M L hs w x hm

include hα in
theorem pieceEquiv_mul (w : Omega U n j) (a : U.space k) (x : R) :
    (pieceEquiv hr M L hs hα (k+j) (omegaMul a w)).val x =
      (pieceEquiv hr M L hs hα j w).val (a.val*x) := dual_mul M L hs hr w a x

include hα in
theorem multiplication_generator (e : R ≃ₗ[R] Coind (MvPolynomial σ K) R (MvPolynomial σ K))
    (he : ∀ (i : ℤ) (x : R), x ∈ U.space i ↔ Dilated α ((d:ℤ)*n-(i+j)) (e x).lin) :
    ∃ w : Omega U n j, Generates w ∧ dual M L hs hr w = (e 1).lin ∧
      ∀ (i : ℤ) (a : U.space i), dual M L hs hr (omegaMul a w) = (e a.val).lin := by
  have h1 := (he 0 1).mp U.one
  rw [zero_add] at h1
  obtain ⟨w,hw⟩ := from_dual L hs hα hr M h1
  have h := (dual_iff M L hs hr).mpr hw
  have ht (i : ℤ) (a : U.space i) : dual M L hs hr (omegaMul a w) = (e a.val).lin := by
    apply LinearMap.ext
    intro x
    rw [dual_mul,h,mul_comm a.val]
    have hu : e a.val = a.val • e 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [hu]
    rfl
  refine ⟨w,?_,h,ht⟩
  intro i
  constructor
  · intro a b hab
    have eq := (ht i a).symm.trans ((congrArg (dual M L hs hr) hab).trans (ht i b))
    exact Subtype.ext (e.injective eq)
  intro v
  obtain ⟨a,ha⟩ := e.surjective (Coind.ofLin (dual M L hs hr v))
  have hd : a ∈ U.space i := (he i a).mpr (by
    rw [ha]
    exact dual_degree hα hr M L hs v)
  exact ⟨⟨a,hd⟩,dual_injective M L hs hr _ ((ht i ⟨a,hd⟩).trans (congrArg Coind.lin ha))⟩

end Parameter

include hα in
theorem shift_generator [IsNoetherianRing R] (M : Residues U r Finset.univ d n)
    (L : Internal U) (hs : Vertex.Free.System K (Degree U) d r)
    (he : Shift α (Degree U) d r j) : ∃ w : Omega U n j, Generates w := by
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) R := IsScalarTower.of_algebraMap_eq
    (fun c => ((aeval (R := K) r).commutes c).symm)
  obtain ⟨e,he⟩ := he
  have hn : Fintype.card σ = n := M.card
  rw [hn] at he
  obtain ⟨w,hw,_⟩ := multiplication_generator hα (fun _ => rfl) M L hs e he
  exact ⟨w,hw⟩

include hα in
theorem canonical_generator [IsDomain R] [CharP K 2]
    (h : CanonicalForm α (Degree U) n j) : ∃ w : Omega U n j, Generates w := by
  obtain ⟨d,σ,hσ,r,hn,hs,he⟩ := h.iso
  let := (aeval (R := K) r).toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial σ K) R := hs.finite
  let := IsNoetherianRing.of_finite (MvPolynomial σ K) R
  obtain ⟨L⟩ := h.grading
  subst n
  obtain ⟨M⟩ := residues_exist L hs Finset.univ
  exact shift_generator hα M L hs he

#print axioms CanonicalOrbit.pieceEquiv
#print axioms CanonicalOrbit.pieceEquiv_spec
#print axioms CanonicalOrbit.pieceEquiv_mul
#print axioms CanonicalOrbit.multiplication_generator
#print axioms CanonicalOrbit.canonical_generator

end CanonicalOrbit
