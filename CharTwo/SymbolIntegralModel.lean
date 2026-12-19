import CharTwo.SymbolIntegralRank

/-!
# The lattice in a finite space of rational functions

An integral model has scalar coordinate tests in characteristic zero
and characteristic two. Rational coordinates are finitely supported,
as for Laurent polynomials on the open cell. Intersecting a rational
subspace with the model produces a finite free integral lattice. The
proof uses a support bound for an arbitrary rational basis and the
principal ideal domain theorem over the integers.
-/
namespace CharTwo.Symbol.Integral
noncomputable section
set_option autoImplicit false

variable {K L V A ι : Type} [Field K] [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup A] [Module K A]

/-- Common integral functions with generic and special fibers. The
coordinates can be indexed by all Laurent monomials on the open cell. -/
structure Model (K L V A ι : Type) [Field K] [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup A] [Module K A] where
  q : L →ₗ[ℤ] V
  inj : Function.Injective q
  span : Submodule.span ℚ (Set.range q) = ⊤
  red : L →ₗ[ℤ] A
  ker : ∀ x, red x = 0 → ∃ y, x = y+y
  coeff : L →ₗ[ℤ] (ι → ℤ)
  generic : V →ₗ[ℚ] (ι →₀ ℚ)
  special : A →ₗ[K] (ι → K)
  qCoeff : ∀ x i, generic (q x) i = (coeff x i : ℚ)
  redCoeff : ∀ x i, special (red x) i = (coeff x i : K)
  qTest : Function.Injective generic
  redTest : Function.Injective special

namespace Model
variable (D : Model K L V A ι)

theorem clear (v : V) : ∃ n : ℤ, n ≠ 0 ∧ ∃ x : L, D.q x = (n : ℚ) • v := by
  have h : v ∈ Submodule.span ℚ (Set.range D.q) := by rw [D.span]; trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨1,one_ne_zero,a,by rw [Int.cast_one,one_smul]⟩
  | zero => exact ⟨1,one_ne_zero,0,by rw [map_zero,smul_zero]⟩
  | add v w _ _ hv hw =>
    obtain ⟨n,hn,x,hx⟩ := hv
    obtain ⟨m,hm,y,hy⟩ := hw
    refine ⟨n*m,mul_ne_zero hn hm,m • x + n • y,?_⟩
    rw [map_add,map_zsmul,map_zsmul,hx,hy,← Int.cast_smul_eq_zsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ,smul_smul,smul_smul,mul_comm (m : ℚ),
      ← smul_add,Int.cast_mul]
  | smul r v _ hv =>
    obtain ⟨n,hn,x,hx⟩ := hv
    refine ⟨n*r.den,mul_ne_zero hn (Int.natCast_ne_zero.mpr r.den_ne_zero),r.num • x,?_⟩
    rw [map_zsmul,hx,← Int.cast_smul_eq_zsmul ℚ,smul_smul,smul_smul,
      Int.cast_mul,Int.cast_natCast,mul_assoc,Rat.den_mul_eq_num,mul_comm]

def lattice (U : Submodule ℚ V) : Submodule ℤ L := (U.restrictScalars ℤ).comap D.q

theorem mem_lattice (U : Submodule ℚ V) (x : L) : x ∈ D.lattice U ↔ D.q x ∈ U := Iff.rfl

variable (U : Submodule ℚ V)

theorem lattice_ker (x : D.lattice U) (hx : D.red x.val = 0) :
    ∃ y : D.lattice U, x = y+y := by
  obtain ⟨y,hy⟩ := D.ker x.val hx
  have hm : D.q y ∈ U := by
    have h := (D.mem_lattice U _).mp x.property
    rw [hy,map_add,← two_smul ℚ] at h
    exact (U.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp h
  exact ⟨⟨y,hm⟩,Subtype.ext hy⟩

variable [Module.Finite ℚ U]

theorem support : ∃ S : Finset ι, ∀ x ∈ U, ∀ i ∉ S, D.generic x i = 0 := by
  classical
  let b := Module.finBasis ℚ U
  let S := Finset.univ.biUnion (fun i => (D.generic (b i).val).support)
  refine ⟨S,fun x hx j hj => ?_⟩
  have he := congrArg (D.generic.comp U.subtype) (b.sum_repr ⟨x,hx⟩)
  change _ = D.generic x at he
  rw [← he,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hn : j ∉ (D.generic (b i).val).support :=
    fun h => hj (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
  rw [map_smul,Finsupp.smul_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    Finsupp.notMem_support_iff.mp hn,smul_zero]

theorem lattice_finite : Module.Finite ℤ (D.lattice U) ∧ Module.Free ℤ (D.lattice U) := by
  obtain ⟨S,hS⟩ := D.support U
  let f : D.lattice U →ₗ[ℤ] (S → ℤ) :=
    LinearMap.pi (fun i => (LinearMap.proj i.val).comp (D.coeff.comp (D.lattice U).subtype))
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply D.inj
    apply D.qTest
    ext i
    by_cases hi : i ∈ S
    · rw [D.qCoeff,D.qCoeff,show D.coeff x.val i = D.coeff y.val i from congrFun h ⟨i,hi⟩]
    · rw [hS _ x.property i hi,hS _ y.property i hi]
  let := Module.Finite.of_injective f hf
  let := Function.Injective.moduleIsTorsionFree f hf (fun z x => map_smul f z x)
  exact ⟨inferInstance,inferInstance⟩

def rational : D.lattice U →ₗ[ℤ] U :=
  (D.q.domRestrict (D.lattice U)).codRestrict (U.restrictScalars ℤ) (fun x => x.property)

omit [Module.Finite ℚ U] in
theorem rational_clear (v : U) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : D.lattice U, D.rational U x = (n : ℚ) • v := by
  obtain ⟨n,hn,x,hx⟩ := D.clear v.val
  have hm : D.q x ∈ U := hx.symm ▸ U.smul_mem (n : ℚ) v.property
  exact ⟨n,hn,⟨x,hm⟩,Subtype.ext hx⟩

theorem rational_rank : Module.finrank ℚ U ≤ Module.finrank ℤ (D.lattice U) := by
  let := (D.lattice_finite U).1
  let := (D.lattice_finite U).2
  let J := Fin (Module.finrank ℤ (D.lattice U))
  let b := Module.finBasis ℤ (D.lattice U)
  let f : (J → ℚ) →ₗ[ℚ] U :=
    { toFun := fun c => ∑ j, c j • D.rational U (b j)
      map_add' := fun x y => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun c x => by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
        RingHom.id_apply] }
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨n,hn,x,hx⟩ := D.rational_clear U v
    have he := congrArg (D.rational U) (b.sum_repr x)
    rw [hx,map_sum] at he
    let c : J → ℚ := fun j => b.repr x j
    have hc : f c = (n : ℚ) • v := by
      change (∑ j, c j • D.rational U (b j)) = _
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
      rw [map_zsmul,← Int.cast_smul_eq_zsmul ℚ]
    exact ⟨(n : ℚ)⁻¹ • c,by rw [map_smul,hc,inv_smul_smul₀ (Int.cast_ne_zero.mpr hn)]⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hf
  simpa only [Module.finrank_fintype_fun_eq_card,J,Fintype.card_fin] using h

theorem reduction_rank [CharP K 2] (W : Submodule K A) [Module.Finite K W]
    (hw : ∀ x : L, D.q x ∈ U → D.red x ∈ W) :
    Module.finrank ℚ U ≤ Module.finrank K W := by
  let := (D.lattice_finite U).1
  let := (D.lattice_finite U).2
  exact (D.rational_rank U).trans
    (rank (D.red.comp (D.lattice U).subtype) (D.lattice_ker U) D.special D.redTest
      (fun x i => ⟨_,D.redCoeff x.val i⟩) W (fun x => hw _ x.property))

end Model
end
end CharTwo.Symbol.Integral
