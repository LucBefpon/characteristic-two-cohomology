import CharTwo.BarScalarChain
import CharTwo.ScalarExtension
import CharTwo.FrobeniusFactors

/-!
# Descent coefficients of normalized cochains

Selecting a linear coefficient of an extended cochain on words
from the original space gives a cochain over the ground field.
Since cochains have bounded length and each length is tested on
finitely many words, only finitely many coefficients occur. The
field extension itself may have infinite dimension.
-/

namespace CharTwo.Bar.Change
noncomputable section
open Cochain
set_option autoImplicit false

variable {K V L W : Type} [Field K] [Field L] [Algebra K L] [NonUnitalRing V] [Module K V]
    [NonUnitalRing W] [Module L W] {j : Change K L V W}

structure Semilinear (j : Change K L V W) : Prop where
  add : ∀ x y, j.into (x+y) = j.into x + j.into y
  smul : ∀ (c : K) x, j.into (c • x) = algebraMap K L c • j.into x

namespace Semilinear
variable (h : j.Semilinear)

def coeff (u : L →ₗ[K] K) : Cochain L W →+ Cochain K V where
  toFun g := ⟨fun l => u (g (l.map j.into)),by
    constructor
    · intro l r
      simp only [List.map_append,List.map_cons]
      constructor
      · intro x y
        rw [h.add,(g.multi _ _).map_add,map_add]
      · intro c x
        rw [h.smul,(g.multi _ _).map_smul,smul_eq_mul,← Algebra.smul_def,map_smul]
    · obtain ⟨n,hn⟩ := g.bounded
      refine ⟨n,fun l hl => ?_⟩
      change u (g (l.map j.into)) = 0
      rw [hn (l.map j.into) (by simpa using hl),map_zero]⟩
  map_zero' := Cochain.ext fun l => map_zero u
  map_add' g t := Cochain.ext fun l => map_add u (g (l.map j.into)) (t (l.map j.into))

theorem coeff_apply (u : L →ₗ[K] K) (g : Cochain L W) (l : List V) :
    h.coeff u g l = u (g (l.map j.into)) := rfl

theorem coeff_shift (u : L →ₗ[K] K) (g : Cochain L W) (x : V) :
    shift x (h.coeff u g) = h.coeff u (shift (j.into x) g) := rfl

theorem coeff_d [IsScalarTower K V V] [SMulCommClass K V V]
    [IsScalarTower L W W] [SMulCommClass L W W] (u : L →ₗ[K] K) (g : Cochain L W) :
    h.coeff u (d L W g) = d K V (h.coeff u g) := by
  ext l
  induction l generalizing g with
  | nil => rw [h.coeff_apply,List.map_nil,d_nil,d_nil,map_zero]
  | cons x l ih =>
    rw [h.coeff_apply,List.map_cons,d_cons,d_cons,map_add,h.coeff_shift,
      ← ih,h.coeff_apply]
    congr 1
    cases l with
    | nil => exact map_zero u
    | cons y l =>
      change u (g (j.into x * j.into y :: l.map j.into)) = _
      rw [← j.mul]
      rfl

include h in
theorem ext_basis {β : Type} (b : Module.Basis β K V) {g t : Cochain L W}
    (he : ∀ l : List β, g ((l.map b).map j.into) = t ((l.map b).map j.into)) :
    g = t := by
  apply j.unique
  intro l
  apply AffineGroup.Representation.dual_ext (K := K)
  intro u
  have hc : h.coeff u g - h.coeff u t = 0 := by
    apply cochain_zero_of_basis b
    intro w
    rw [Cochain.sub_apply,h.coeff_apply,h.coeff_apply,he,sub_self]
  exact congrArg (fun y : Cochain K V => y l) (sub_eq_zero.mp hc)

variable [Module.Finite K V]

theorem coeff_smul (u : L →ₗ[K] K) (c : L) (f : Cochain K V) :
    h.coeff u (c • j.cochain f) = u c • f := by
  ext l
  rw [h.coeff_apply,Cochain.smul_apply,j.cochain_apply,smul_eq_mul,mul_comm,
    ← Algebra.smul_def,map_smul,Cochain.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem coeff_sum (s : Finset (Scalar.Idx K L)) (v : Scalar.Idx K L → Cochain K V)
    {k : Scalar.Idx K L} (hk : k ∈ s) :
    h.coeff ((Scalar.basis K L).coord k) (∑ i ∈ s, Scalar.basis K L i • j.cochain (v i)) = v k := by
  classical
  rw [map_sum,Finset.sum_eq_single_of_mem k hk]
  · rw [h.coeff_smul,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same,one_smul]
  intro i _ hi
  rw [h.coeff_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hi.symm,zero_smul]

theorem expand (g : Cochain L W) :
    ∃ s : Finset (Scalar.Idx K L), ∑ i ∈ s, Scalar.basis K L i •
      j.cochain (h.coeff ((Scalar.basis K L).coord i) g) = g := by
  classical
  obtain ⟨n,hn⟩ := g.bounded
  let b := Module.finBasis K V
  let e := Scalar.basis K L
  let t (l : List (Fin (Module.finrank K V))) := g ((l.map b).map j.into)
  let s := (shortWords (Fin (Module.finrank K V)) n).biUnion fun l => (e.repr (t l)).support
  refine ⟨s,h.ext_basis b (fun l => ?_)⟩
  have hs : (e.repr (t l)).support ⊆ s := by
    by_cases hl : l.length ≤ n
    · exact fun i hi => Finset.mem_biUnion.mpr ⟨l,mem_shortWords.mpr hl,hi⟩
    have ht : t l = 0 := hn _ (by simp only [List.length_map];omega)
    simp [ht]
  rw [sum_apply]
  refine Eq.trans (b := ∑ i ∈ s, e.repr (t l) i • e i) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Cochain.smul_apply,j.cochain_apply,h.coeff_apply,
        smul_eq_mul,mul_comm,← Algebra.smul_def]
      rfl
  · rw [← Finset.sum_subset hs (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_smul])]
    exact e.linearCombination_repr (t l)

end Semilinear
end
end CharTwo.Bar.Change
