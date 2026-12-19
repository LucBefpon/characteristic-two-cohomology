import CharTwo.HeightCount
import CharTwo.SymbolHighest

/-! # The upper fixed algebra with its actual torus grading -/
namespace CharTwo.AffineGroup.Flag.Data
open AddMonoidAlgebra
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K]
  (d : F.Data) (X : G.AlgebraAction B) (e : B →ₐ[K] K)

theorem normalizes_upper (t : G.Point K) (ht : t ∈ d.weights.torus) (u : G.Point K)
    (hu : u ∈ d.weights.upper) : t⁻¹*u*t ∈ d.weights.upper := by
  have ht' : t ∈ F.plus := by
    have hh : t ∈ F.plus ⊓ F.minus := by rw [F.opposite]; exact ht
    exact hh.1
  obtain ⟨hp,n,hn⟩ := hu
  refine ⟨F.plus.mul_mem (F.plus.mul_mem (F.plus.inv_mem ht') hp) ht',n,?_⟩
  calc
    _ = (t⁻¹*u*(t⁻¹)⁻¹) ^ (2^n : ℕ) := by rw [inv_inv]
    _ = 1 := by rw [conj_pow, hn, mul_one, mul_inv_cancel]

theorem upper_stable (t : G.Point K) (ht : t ∈ d.weights.torus) (x : B) (hx : x ∈ X.upperFixed F) :
    Representation.onPoints X.rep t x ∈ X.upperFixed F := by
  rw [X.act_rep]
  intro u hu
  have he : u*t = t*(t⁻¹*u*t) := by simp [mul_assoc]
  rw [← AlgHom.comp_apply, ← X.act_mul, he, X.act_mul, AlgHom.comp_apply,
    hx _ (d.normalizes_upper t ht u hu)]

theorem upper_proj (x : X.upperFixed F) (i : F.P) :
    (d.split X.rep).proj i x.val ∈ X.upperFixed F :=
  (d.split X.rep).proj_mem (S := (X.upperFixed F).toSubmodule) (d.upper_stable X) x.property i

/-- Read the coefficients on the highest lines using the common base point. -/
def upperLinear : X.upperFixed F →ₗ[K] AddMonoidAlgebra K d.Λ where
  toFun x := by
    let f (i : d.Λ) := e ((d.split X.rep).proj i.val x.val)
    have hf : (Function.support f).Finite := by
      let j : d.Λ → F.P := Subtype.val
      apply (((d.split X.rep).support x.val).finite_toSet.preimage
        (show Set.InjOn j _ from Subtype.val_injective.injOn)).subset
      intro i hi
      by_contra hn
      exact hi (show e ((d.split X.rep).proj i.val x.val) = 0 by
        exact (congrArg e ((d.split X.rep).zero_outside hn)).trans (map_zero _))
    exact ofCoeff (Finsupp.ofSupportFinite f hf)
  map_add' x y := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    change e ((d.split X.rep).proj i.val (x.val+y.val)) = e ((d.split X.rep).proj i.val x.val) +
      e ((d.split X.rep).proj i.val y.val)
    rw [map_add, map_add]
  map_smul' r x := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    change e ((d.split X.rep).proj i.val (r • x.val)) = r • e ((d.split X.rep).proj i.val x.val)
    rw [map_smul, map_smul]

theorem upper_coeff (x : X.upperFixed F) (i : d.Λ) :
    (d.upperLinear X e x).coeff i = e ((d.split X.rep).proj i.val x.val) := rfl

theorem upper_single (x : X.upperFixed F) (i : d.Λ) (hx : x.val ∈ d.weight X.rep i.val) :
    d.upperLinear X e x = single i (e x.val) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [d.upper_coeff, coeff_single]
  by_cases he : j = i
  · subst j
    rw [(d.split X.rep).proj_same hx, Finsupp.single_eq_same]
  · rw [(d.split X.rep).proj_other (fun h => he (Subtype.ext h)) hx,
      Finsupp.single_eq_of_ne he, map_zero]

/-- Existence of a section nonzero at the identity. No basis is specified. -/
def HasSections : Prop := ∀ i : d.Λ, ∃ f : d.nabla i.val, f.val 1 = 1

theorem hasSections_of_normal (h : ∀ i : d.Λ, Nonempty (NormalSection d.weights i.val)) :
    d.HasSections := fun i => ⟨(h i).some.f,(h i).some.norm⟩

namespace Peaks
variable {d X e} (p : d.Peaks X e)
include p

theorem upper_test (x : X.upperFixed F) (i : F.P) (hn : (d.split X.rep).proj i x.val ≠ 0) :
    e ((d.split X.rep).proj i x.val) ≠ 0 ∧ i ∈ d.Λ :=
  p.test i _ hn ⟨(d.split X.rep).weight_proj _ _,
    fun u hu => (X.act_rep _ _).trans (d.upper_proj X x i u hu)⟩

@[elab_as_elim] theorem upper_induction {P : X.upperFixed F → Prop} (x : X.upperFixed F)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (weight : ∀ i : d.Λ, ∀ x : X.upperFixed F, x.val ∈ d.weight X.rep i.val → P x) : P x := by
  let s := d.split X.rep
  let v (i : F.P) : X.upperFixed F := ⟨s.proj i x.val,d.upper_proj X x i⟩
  have he : ∑ i ∈ s.support x.val, v i = x := by
    apply Subtype.ext
    change (X.upperFixed F).val _ = _
    rw [map_sum]
    exact s.sum_proj x.val
  rw [← he]
  apply Finset.sum_induction _ _ add zero
  intro i _
  by_cases hn : (v i).val = 0
  · rw [show v i = 0 from Subtype.ext hn]
    exact zero
  exact weight ⟨i,(p.upper_test x i hn).2⟩ (v i) (s.weight_proj _ _)

theorem upper_mul (x y : X.upperFixed F) :
    d.upperLinear X e (x*y) = d.upperLinear X e x * d.upperLinear X e y := by
  induction x using p.upper_induction with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | weight i x hi =>
    induction y using p.upper_induction with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | weight j y hj =>
      rw [d.upper_single X e x i hi, d.upper_single X e y j hj, single_mul_single,
        d.upper_single X e (x*y) (i+j) (d.weight_mul X hi hj), Subalgebra.coe_mul, map_mul]

def upperMap (p : d.Peaks X e) : X.upperFixed F →ₐ[K] AddMonoidAlgebra K d.Λ :=
  AlgHom.ofLinearMap (d.upperLinear X e) (by
    rw [d.upper_single X e 1 0 (d.weight_one X), Subalgebra.coe_one, map_one, one_def]) p.upper_mul

theorem upper_injective : Function.Injective p.upperMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  apply (d.split X.rep).zero_of_proj
  intro i
  by_contra hn
  obtain ⟨hne,hi⟩ := p.upper_test x i hn
  exact hne (congrArg (fun f : AddMonoidAlgebra K d.Λ => f.coeff ⟨i,hi⟩) hx)

theorem upper_weight (a : F.P) (x : X.upperFixed F) :
    x.val ∈ d.weight X.rep a ↔ ∀ i : d.Λ, i.val ≠ a → (p.upperMap x).coeff i = 0 := by
  constructor
  · intro hx i hi
    change e ((d.split X.rep).proj i.val x.val) = 0
    rw [(d.split X.rep).proj_other hi hx, map_zero]
  · intro h
    rw [← (d.split X.rep).sum_proj x.val]
    refine (d.weight X.rep a).sum_mem fun i _ => ?_
    by_cases hn : (d.split X.rep).proj i x.val = 0
    · exact hn ▸ Submodule.zero_mem _
    obtain ⟨hne,hi⟩ := p.upper_test x i hn
    have he : i = a := by_contra fun ne => hne (h ⟨i,hi⟩ ne)
    subst i
    exact (d.split X.rep).weight_proj _ _

theorem normalized (full : p.Full) (sec : d.HasSections) (i : d.Λ) :
    ∃ x : X.upperFixed F, x.val ∈ d.weight X.rep i.val ∧ e x.val = 1 := by
  obtain ⟨f,hf⟩ := sec i
  let m := d.height i.val
  let j : p.expansion.row m := ⟨i,p.expansion.mem_row.mpr rfl⟩
  obtain ⟨x,hx⟩ := full m (Pi.single j f)
  have hv : d.matrix X e i.val x.val 1 = 1 := by
    have eq := congrFun hx j
    rw [Pi.single_eq_same] at eq
    exact (congrArg (fun z : d.nabla i.val => z.val 1) eq).trans hf
  rw [matrix_apply, inv_one, X.act_one, AlgHom.id_apply] at hv
  have hu := (d.split X.rep).proj_highest p.up x.property (i := i.val) rfl
  exact ⟨⟨_,fun u h => (X.act_rep _ _).symm.trans (hu.2 u h)⟩,hu.1,hv⟩

theorem upper_surjective (full : p.Full) (sec : d.HasSections) : Function.Surjective p.upperMap := by
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single i c =>
    obtain ⟨x,hx,he⟩ := p.normalized full sec i
    refine ⟨c • x,?_⟩
    rw [map_smul]
    change c • d.upperLinear X e x = _
    rw [d.upper_single X e x i hx, he, smul_single, smul_eq_mul, mul_one]

def upperIso (full : p.Full) (sec : d.HasSections) : d.UpperIso X where
  equiv := AlgEquiv.ofBijective p.upperMap ⟨p.upper_injective,p.upper_surjective full sec⟩
  weight := p.upper_weight

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
