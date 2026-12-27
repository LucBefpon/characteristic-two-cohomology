import CharTwo.SymbolRationalCoefficients

/-!
# A finite Peter–Weyl lower bound over the ground field

For any finite collection of distinct simple highest-weight modules the
coefficient space in the two-sided regular representation has dimension
equal to the sum of squares. Its height restriction needs only a torus
normalizer element reversing the height on the semisimple directions.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.SimpleFamily CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r : ℕ}
  {T : G.Torus r} {ht : Lattice r → ℤ}

/-- The simple module and its one-dimensional highest line. -/
structure HighestSimple (T : G.Torus r) (ht : Lattice r → ℤ) (i : Lattice r)
    (V : G.Representation M) where
  simple : ∀ x : M, x ≠ 0 →
    Submodule.span K (Set.range (fun g => V.onPoints g x)) = ⊤
  top : M
  nonzero : top ≠ 0
  weight : top ∈ (T.weightData ht).eig V.onPoints i
  peak : ∀ a (x : M), x ∈ (T.weightData ht).eig V.onPoints a → x ≠ 0 →
    ht a < ht i ∨ (a = i ∧ ∃ c : K, x = c • top)

/-- The group element need not square to one in the generic fiber. -/
structure HeightReversal (T : G.Torus r) (ht : Lattice r → ℤ) where
  y : G.Point K
  w : Lattice r → Lattice r
  acts : ∀ t, ∃ u, T.τ t * y = y * T.τ u ∧ ∀ j, character j u = character (w j) t
  height : ∀ i, ht (w i) = ht (-i)

namespace HighestSimple
variable {V : G.Representation M} {i : Lattice r} (h : HighestSimple T ht i V)

include h

theorem upper {a : Lattice r} {x : M} (hx : x ∈ (T.weightData ht).eig V.onPoints a)
    (hn : x ≠ 0) : ht a ≤ ht i := by
  rcases h.peak _ _ hx hn with he|⟨rfl,_⟩
  · exact he.le
  · exact le_rfl

theorem dual (u : HeightReversal T ht) {a : Lattice r} {x : M}
    (hx : x ∈ (T.weightData ht).eig V.onPoints a) (hn : x ≠ 0) : ht (-a) ≤ ht i := by
  rw [← u.height]
  apply h.upper (x := V.onPoints u.y x)
  · rintro _ ⟨t,rfl⟩
    obtain ⟨v,hv,he⟩ := u.acts t
    have heig := ((T.weightData ht).mem_eig _).mp hx (T.τ v) ⟨v,rfl⟩
    change _ = T.χ a (T.τ v) • _ at heig
    change _ = T.χ (u.w a) (T.τ t) • _
    rw [← mul_apply_eq_comp,← map_mul,hv,map_mul,mul_apply_eq_comp,heig,
      T.χ_apply,he,T.χ_apply,map_smul]
  · intro he
    have e := congrArg (V.onPoints u.y⁻¹) he
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at e
    exact hn e

theorem stage (u : HeightReversal T ht) (sep : Function.Injective G.regular)
    (f : M →ₗ[K] K) (x : M) {m : ℤ} (hm : ht i + ht i ≤ m) :
    V.coeff f x ∈ (IntegralHopf.biSplit T ht).level m :=
  (IntegralHopf.biSplit T ht).level_mono hm (V.coeff_stage T ht f x sep
    (fun _ _ hx hn => ⟨h.upper hx hn,h.dual u hx hn⟩))

omit h

variable {I : Type} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
  {label : I → Lattice r} {rep : ∀ i, G.Representation (N i)}
  (p : ∀ i, HighestSimple T ht (label i) (rep i)) (inj : Function.Injective label)

def family : SimpleFamily (T.weightData ht) N where
  label := label
  distinct := inj
  act i := (rep i).onPoints
  split i := T.rationalSplit ht (rep i)
  simple i := (p i).simple
  top i := (p i).top
  nonzero i := (p i).nonzero
  weight i := (p i).weight
  peak i := (p i).peak

variable [Fintype I] [∀ i, Module.Finite K (N i)]

def coefficients (rep : ∀ i, G.Representation (N i)) : Source K N →ₗ[K] A where
  toFun x := ∑ i, ∑ j, (rep i).coeff (coord i j) (x i j)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

include p inj in
theorem coefficients_injective : Function.Injective (coefficients rep) := by
  have he (x : Source K N) : G.regular (coefficients rep x) = (family p inj).matrix x := by
    funext g
    change G.regular (∑ i, ∑ j, (rep i).coeff (coord i j) (x i j)) g = _
    simp only [map_sum,Finset.sum_apply,Representation.regular_coeff]
    rfl
  intro x y hxy
  apply (family p inj).matrix_injective
  rw [← he,hxy,he]

include p inj in
theorem coefficient_space (u : HeightReversal T ht) (sep : Function.Injective G.regular)
    {m : ℤ} (height : ∀ i, ht (label i) + ht (label i) ≤ m) :
    ∃ U : Submodule K A, Module.Finite K U ∧ U ≤ (IntegralHopf.biSplit T ht).level m ∧
      Module.finrank K U = ∑ i, Module.finrank K (N i) * Module.finrank K (N i) := by
  refine ⟨(coefficients rep).range,inferInstance,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      (p i).stage u sep (coord i j) (x i j) (height i)
  · rw [LinearMap.finrank_range_of_inj (coefficients_injective p inj),source_rank]

end HighestSimple
end
end CharTwo.AffineGroup
