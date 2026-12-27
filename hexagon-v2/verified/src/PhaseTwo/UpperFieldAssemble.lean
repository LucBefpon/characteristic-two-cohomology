import CharTwo.SymbolTorusProjection

/-! # Assembling maps from the torus weight spaces -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {K A R S : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)

abbrev eig (i : Lattice r) := T.testWeights.eig G.diagonal i

theorem eig_scalar (c : K) : algebraMap K A c ∈ eig T 0 := by
  apply T.test_eig_iff.mpr
  intro t
  rw [diagonal_apply,AlgHom.commutes,character_zero,Units.val_one,one_smul]

theorem eig_mul {i j : Lattice r} {a b : A} (ha : a ∈ eig T i) (hb : b ∈ eig T j) :
    a * b ∈ eig T (i+j) := by
  apply T.test_eig_iff.mpr
  intro t
  rw [diagonal_apply,map_mul,← diagonal_apply,← diagonal_apply,T.test_eig_iff.mp ha t,
    T.test_eig_iff.mp hb t,smul_mul_assoc,mul_smul_comm,smul_smul,character_add,Units.val_mul]

theorem by_eig {P : A → Prop} (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (pure : ∀ i a, a ∈ eig T i → P a) (x : A) : P x := by
  rw [← T.diagonal_split.sum_proj x]
  exact Finset.sum_induction _ _ (fun a b h k => add a b h k) zero
    fun i _ => pure i _ (T.diagonal_split.weight_proj _ _)

theorem agree (f g : A →ₐ[K] R) (h : ∀ i a, a ∈ eig T i → f a = g a) : f = g := by
  apply AlgHom.ext
  exact by_eig T (P := fun z => f z = g z)
    (by rw [map_zero,map_zero]) (fun _ _ ha hb => by rw [map_add,map_add,ha,hb]) h

variable (f : Lattice r → A →+ R)

def combine (x : A) : R :=
  ∑ i ∈ T.diagonal_split.support x, f i (T.diagonal_split.proj i x)

omit [Algebra K R] in
theorem combine_sum (x : A) (s : Finset (Lattice r)) (h : T.diagonal_split.support x ⊆ s) :
    combine T f x = ∑ i ∈ s, f i (T.diagonal_split.proj i x) :=
  Finset.sum_subset h fun i _ hi => by
    rw [show T.diagonal_split.proj i x = 0 from T.diagonal_split.zero_outside hi,map_zero]

def combineAdd : A →+ R where
  toFun := combine T f
  map_zero' := by simp [combine]
  map_add' x y := by
    let s := T.diagonal_split.support
    let t := s (x+y) ∪ (s x ∪ s y)
    rw [combine_sum T f _ t Finset.subset_union_left,
      combine_sum T f x t (Finset.subset_union_left.trans Finset.subset_union_right),
      combine_sum T f y t (Finset.subset_union_right.trans Finset.subset_union_right)]
    simp only [map_add,Finset.sum_add_distrib]

omit [Algebra K R] in
theorem combine_pure {i : Lattice r} {x : A} (hx : x ∈ eig T i) :
    combineAdd T f x = f i x := by
  change combine T f x = _
  rw [combine_sum T f _ (insert i (T.diagonal_split.support x)) (Finset.subset_insert _ _),
    Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _),T.diagonal_split.proj_same hx]
  intro j _ h
  rw [T.diagonal_split.proj_other h hx,map_zero]

variable (hs : ∀ c : K, f 0 (algebraMap K A c) = algebraMap K R c)
    (hp : ∀ i j a b, a ∈ eig T i → b ∈ eig T j → f (i+j) (a*b) = f i a * f j b)

include hp in
omit [Algebra K R] in
theorem combine_mul (x y : A) :
    combineAdd T f (x*y) = combineAdd T f x * combineAdd T f y := by
  rw [← T.diagonal_split.sum_proj x,← T.diagonal_split.sum_proj y,
    Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hi := T.diagonal_split.weight_proj i x
  have hj := T.diagonal_split.weight_proj j y
  rw [combine_pure T f (eig_mul T hi hj),combine_pure T f hi,combine_pure T f hj,hp _ _ _ _ hi hj]

def combineAlg : A →ₐ[K] R where
  toFun := combineAdd T f
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    have h := combine_pure T f (eig_scalar T 1)
    rwa [hs,map_one (algebraMap K A),map_one (algebraMap K R)] at h
  map_mul' := combine_mul T f hp
  commutes' c := (combine_pure T f (eig_scalar T c)).trans (hs c)

theorem combine_alg {i : Lattice r} {x : A} (hx : x ∈ eig T i) :
    combineAlg T f hs hp x = f i x := combine_pure T f hx

end PhaseTwo.UpperField
