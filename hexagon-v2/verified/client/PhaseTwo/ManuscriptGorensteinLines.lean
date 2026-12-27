import PhaseTwo.ManuscriptIdeal
import PhaseTwo.ManuscriptEarlyCartanEquivalence

/-!
# Upper invariants of ordinary orbit normalizations

Adapt the point evaluation construction of `CharTwo.HeightUpper` to the
sublattice cut in Proposition 7.1. A nonvanishing base point supplies the
normalization on all the highest lines simultaneously.
-/
namespace PhaseTwo.ManuscriptGorenstein
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open _root_.PhaseTwo.Manuscript.Cartan AddMonoidAlgebra
variable [IsAlgClosed K] (d : F.Data) (X : G.AlgebraAction B) (e : B →ₐ[K] K)
  (M : AddSubmonoid F.P)

/-- Read the coefficients on the highest lines using the common base point. -/
def upperLinear : X.upperFixed F →ₗ[K] AddMonoidAlgebra K M where
  toFun x := by
    let f (i : M) := e ((d.split X.rep).proj i.val x.val)
    have hf : (Function.support f).Finite := by
      let j : M → F.P := Subtype.val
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

theorem upper_coeff (x : X.upperFixed F) (i : M) :
    (upperLinear d X e M x).coeff i = e ((d.split X.rep).proj i.val x.val) := rfl

theorem upper_single (x : X.upperFixed F) (i : M) (hx : x.val ∈ d.weight X.rep i.val) :
    upperLinear d X e M x = single i (e x.val) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [upper_coeff, coeff_single]
  by_cases he : j = i
  · subst j
    rw [(d.split X.rep).proj_same hx, Finsupp.single_eq_same]
  · rw [(d.split X.rep).proj_other (fun h => he (Subtype.ext h)) hx,
      Finsupp.single_eq_of_ne he, map_zero]


structure OpenLines : Prop where
  test : ∀ i : F.P, ∀ x : B, x ≠ 0 → d.weights.Highest X.rep.onPoints i x →
    e x ≠ 0 ∧ i ∈ M
  occurs : ∀ i : M, Occurs X d i.val

namespace OpenLines
variable {d X e M} (p : OpenLines d X e M)
include p

theorem upper_test (x : X.upperFixed F) (i : F.P) (hn : (d.split X.rep).proj i x.val ≠ 0) :
    e ((d.split X.rep).proj i x.val) ≠ 0 ∧ i ∈ M :=
  p.test i _ hn ⟨(d.split X.rep).weight_proj _ _,
    fun u hu => (X.act_rep _ _).trans (d.upper_proj X x i u hu)⟩

@[elab_as_elim] theorem upper_induction {P : X.upperFixed F → Prop} (x : X.upperFixed F)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (weight : ∀ i : M, ∀ x : X.upperFixed F, x.val ∈ d.weight X.rep i.val → P x) : P x := by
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
    upperLinear d X e M (x*y) = upperLinear d X e M x * upperLinear d X e M y := by
  induction x using p.upper_induction with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | weight i x hi =>
    induction y using p.upper_induction with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | weight j y hj =>
      rw [upper_single d X e M x i hi, upper_single d X e M y j hj, single_mul_single,
        upper_single d X e M (x*y) (i+j) (d.weight_mul X hi hj), Subalgebra.coe_mul, map_mul]

def upperMap (p : OpenLines d X e M) : X.upperFixed F →ₐ[K] AddMonoidAlgebra K M :=
  AlgHom.ofLinearMap (upperLinear d X e M) (by
    rw [upper_single d X e M 1 0 (d.weight_one X), Subalgebra.coe_one, map_one, one_def]) p.upper_mul

theorem upper_injective : Function.Injective p.upperMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  apply (d.split X.rep).zero_of_proj
  intro i
  by_contra hn
  obtain ⟨hne,hi⟩ := p.upper_test x i hn
  exact hne (congrArg (fun f : AddMonoidAlgebra K M => f.coeff ⟨i,hi⟩) hx)

theorem upper_weight (a : F.P) (x : X.upperFixed F) :
    x.val ∈ d.weight X.rep a ↔ ∀ i : M, i.val ≠ a → (p.upperMap x).coeff i = 0 := by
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


theorem normalized (i : M) :
    ∃ x : X.upperFixed F, x.val ∈ d.weight X.rep i.val ∧ e x.val = 1 := by
  obtain ⟨v,hv,hh⟩ := p.occurs i
  have hn := (p.test i.val v hv hh).1
  let y : X.upperFixed F := ⟨v,fun u hu => (X.act_rep _ _).symm.trans (hh.2 u hu)⟩
  refine ⟨(e v)⁻¹ • y,Submodule.smul_mem _ _ hh.1,?_⟩
  change e ((e v)⁻¹ • v) = _
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]

theorem upper_surjective : Function.Surjective p.upperMap := by
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single i c =>
    obtain ⟨x,hx,he⟩ := p.normalized i
    refine ⟨c • x,?_⟩
    rw [map_smul]
    change c • upperLinear d X e M x = _
    rw [upper_single d X e M x i hx, he, smul_single, smul_eq_mul, mul_one]


end OpenLines

def toCut {d : F.Data} {X : G.AlgebraAction B} {e : B →ₐ[K] K}
    {J : Finset F.P} {L : AddSubgroup F.P} (p : OpenLines d X e (Cut d J L)) :
    Manuscript.Cartan.UpperIso d J L X where
  equiv := AlgEquiv.ofBijective p.upperMap ⟨p.upper_injective,p.upper_surjective⟩
  weight := p.upper_weight

end
end PhaseTwo.ManuscriptGorenstein
