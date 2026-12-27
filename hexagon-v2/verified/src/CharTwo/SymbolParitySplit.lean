import CharTwo.SymbolParitySection

/-! # From individual torus weights to all vectors over every test algebra -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
open scoped TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
variable {M : Type} [AddCommGroup M] [Module K M]

variable [Infinite K] (d : F.Data) (V : G.Representation M)
  (P : Submodule K M) (z : rootsOfUnity 2 R) (c : Rˣ)

theorem zeta_split (hs : ∀ g : G.Point K, ∀ y ∈ P, V.onPoints g y ∈ P)
    (hc : ∀ a, ∀ y ∈ P, y ≠ 0 → y ∈ d.schemeWeight V a → z.val ^ d.height a = c)
    {m : M} (hm : m ∈ P) :
    V.onTest R (d.zeta R z) (1 ⊗ₜ[K] m) = (c : R) ⊗ₜ[K] m := by
  let s := d.split V
  rw [← s.sum_proj m,TensorProduct.tmul_sum,map_sum,TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases he : s.proj a m = 0
  · rw [he,TensorProduct.tmul_zero,map_zero,TensorProduct.tmul_zero]
  have hp := s.proj_mem (fun g _ => hs g) hm a
  have hw : s.proj a m ∈ d.weight V a := s.weight_proj _ _
  rw [d.zeta_weight V z hw,hc a _ hp he (by rw [schemeWeight_eq];exact hw)]

omit [Infinite K] in
theorem test_scalar (g : G.Point R) (c : R)
    (hc : ∀ m ∈ P, V.onTest R g (1 ⊗ₜ[K] m) = c ⊗ₜ[K] m) (v : R ⊗[K] ↥P) :
    V.onTest R g (P.subtype.baseChange R v) = c • P.subtype.baseChange R v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | tmul r m =>
    rw [LinearMap.baseChange_tmul]
    have h : r ⊗ₜ[K] m.val = r • ((1 : R) ⊗ₜ[K] m.val) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    change V.onTest R g (r ⊗ₜ[K] m.val) = c • (r ⊗ₜ[K] m.val)
    rw [h,map_smul,hc m.val m.property,smul_comm c r,TensorProduct.smul_tmul',
      TensorProduct.smul_tmul',TensorProduct.smul_tmul']
    simp only [smul_eq_mul,mul_one]

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

theorem zeta_induced_tmul (i : F.P) (m : d.nabla i) :
    (Induced.rep (G.separating_of_smooth red.smooth) d.weights i).onTest R (d.zeta R z)
      (1 ⊗ₜ[K] m) = ((z.val ^ d.height i : Rˣ) : R) ⊗ₜ[K] m :=
  d.zeta_split _ ⊤ z _ (fun _ _ _ => Submodule.mem_top)
    (fun a _ _ hn hm => d.zeta_induced_weight red z i a hn hm) Submodule.mem_top

theorem zeta_induced (i : F.P) (v : R ⊗[K] ↥(d.nabla i)) :
    (Induced.rep (G.separating_of_smooth red.smooth) d.weights i).onTest R (d.zeta R z) v =
      ((z.val ^ d.height i : Rˣ) : R) • v := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,smul_add]
  | tmul r m =>
    have h : r ⊗ₜ[K] m = r • ((1 : R) ⊗ₜ[K] m) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul,d.zeta_induced_tmul z red,smul_comm _ r,TensorProduct.smul_tmul',
      TensorProduct.smul_tmul',TensorProduct.smul_tmul']
    simp only [smul_eq_mul,mul_one]

end CharTwo.AffineGroup.Flag.Data
