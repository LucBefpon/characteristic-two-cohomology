import CharTwo.SymbolTorusFormal
import CharTwo.SymbolPathOrder

/-!
# Algebraization of equivariant formal paths

A regular function has finite torus support. Distinct indices on a
nonzero character line give distinct characters, hence only finitely
many coefficients can occur for each function. This recovers a
polynomial path from the formal one without approximation.
-/
namespace CharTwo.AffineGroup.Torus
open Polynomial CharTwo.Lattice Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {a : Lattice r} {B : Subgroup (G.Point K)}

structure Scaled (T : G.Torus r) (a : Lattice r) (P : G.Point K[X]) : Prop where
  center : specializeAt 0 P = 1
  scaling : ∀ t x, T.τ t * specializeAt x P * (T.τ t)⁻¹ =
    specializeAt ((character a t : K)*x) P

namespace FormalPath
variable (f : T.FormalPath B a) (ha : a ≠ 0)

include ha in
theorem finite (x : A) : Set.Finite {i | f.q i x ≠ 0} := by
  have hi : Function.Injective (jetWeight a) := by
    intro i j he
    exact Int.ofNat_injective (smul_left_injective ℤ (neg_ne_zero.mpr ha) he)
  apply ((T.diagonal_split.support x).finite_toSet.preimage hi.injOn).subset
  intro i hn
  by_contra hm
  apply hn
  have he := T.projectJet_eq (f.weight (i+1)) (p := f.q) (fun _ _ => rfl) i (by omega)
  rw [← he,projectJet,LinearMap.comp_apply,
    show T.diagonal_split.proj (jetWeight a i) x = 0 from T.diagonal_split.zero_outside hm,
    map_zero]

include ha in
theorem exists_polynomial (x : A) : ∃ p : K[X], ∀ i, p.coeff i = f.q i x := by
  let S := (f.finite ha x).toFinset
  have hs (i : ℕ) : i ∈ S ↔ f.q i x ≠ 0 := Set.Finite.mem_toFinset _
  refine ⟨∑ j ∈ S, monomial j (f.q j x),fun i => ?_⟩
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_monomial,Finsupp.single_eq_same]
  · intro j _ hj
    rw [coeff_monomial,Finsupp.single_eq_of_ne hj.symm]
  · intro hi
    rw [coeff_monomial,Finsupp.single_eq_same]
    exact of_not_not ((hs i).not.mp hi)

omit [Infinite K] in
private theorem poly_ext {p q : K[X]} (h : ∀ i, p.coeff i = q.coeff i) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

def path (f : T.FormalPath B a) (ha : a ≠ 0) : G.Point K[X] := by
  let P (x : A) := (f.exists_polynomial ha x).choose
  have he (x : A) (i : ℕ) : (P x).coeff i = f.q i x :=
    (f.exists_polynomial ha x).choose_spec i
  have h1 : P 1 = 1 := poly_ext fun i => by
    rw [he,(f.jet (i+1)).one i (by omega),coeff_one]
  have hs (c : K) (x : A) : P (c • x) = c • P x := poly_ext fun i => by
    rw [he,map_smul,AddMonoidAlgebra.coeff_smul_apply,he]
  refine ⟨{ toFun := P
            map_one' := h1
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }⟩
  · intro x y
    apply poly_ext
    intro i
    rw [he,(f.jet (i+1)).mul i (by omega),coeff_mul]
    exact Finset.sum_congr rfl (fun u _ => by rw [he,he])
  · exact poly_ext fun i => by rw [he,map_zero,coeff_zero]
  · exact fun x y => poly_ext fun i => by rw [he,map_add,coeff_add,he,he]
  · intro c
    rw [Algebra.algebraMap_eq_smul_one,hs,h1,Algebra.algebraMap_eq_smul_one]

theorem coeff (x : A) (i : ℕ) : ((f.path ha).eval x).coeff i = f.q i x :=
  (f.exists_polynomial ha x).choose_spec i

theorem mem (hc : G.Closed (B : Set (G.Point K))) (z : K) :
    specializeAt z (f.path ha) ∈ B := by
  apply hc.test
  intro x hx
  have he : (f.path ha).eval x = 0 := poly_ext fun i => by
    rw [f.coeff,(f.jet (i+1)).vanishes i (by omega) x hx,coeff_zero]
  rw [specializeAt_eval,he,eval_zero]

theorem scaled : Scaled T a (f.path ha) := by
  constructor
  · apply Point.ext
    apply AlgHom.ext
    intro x
    rw [specializeAt_eval,← coeff_zero_eq_eval_zero,f.coeff,(f.jet 1).zero,Point.one_eval,
      Algebra.algebraMap_self_apply]
  intro t z
  let g := T.τ t
  apply Point.ext
  apply AlgHom.ext
  intro x
  have he : (f.path ha).eval ((conjugate g⁻¹).pull x) =
      ((f.path ha).eval x).comp (C (character a t : K) * X) := by
    apply poly_ext
    intro i
    rw [f.coeff,comp_C_mul_X_coeff,f.coeff,← G.diagonal_apply]
    unfold g
    rw [← map_inv,(f.weight (i+1)) i (by omega),jetWeight,character_smul,character_neg,
      character_inv,inv_inv,zpow_natCast,Units.val_pow_eq_pow_val,mul_comm]
  have hp : g * specializeAt z (f.path ha) * g⁻¹ =
      (conjugate g⁻¹).point (specializeAt z (f.path ha)) := by rw [conjugate_at,inv_inv]
  rw [hp,Hom.point_eval,specializeAt_eval,he,eval_comp,eval_mul,eval_C,eval_X,specializeAt_eval]

end FormalPath

variable {v : G.lie}

structure WeightPath (T : G.Torus r) (a : Lattice r) (v : G.lie) where
  path : G.Point K[X]
  scaled : Scaled T a path
  coeff : ∀ b, (path.eval b).coeff 1 = v.val.lin b

namespace WeightPath
variable (p : T.WeightPath a v) {B : Subgroup (G.Point K)}

theorem inside (h : ∀ c, specializeAt c p.path ∈ B) : v ∈ subgroupLie B := by
  intro b hb
  have he : p.path.eval b = 0 := by
    apply Polynomial.funext
    intro c
    rw [← specializeAt_eval,hb _ (h c),eval_zero]
  rw [← p.coeff,he,coeff_zero]

theorem conjugated {g : G.Point K} (h : ∀ c, g⁻¹*specializeAt c p.path*g ∈ B) :
    localAd g⁻¹ v ∈ subgroupLie B := by
  intro b hb
  have he : p.path.eval ((conjugate g).pull b) = 0 := by
    apply Polynomial.funext
    intro c
    rw [← specializeAt_eval,← Hom.point_eval,conjugate_at,hb _ (h c),eval_zero]
  rw [localAd,inv_inv,Hom.tangent_apply,← p.coeff,he,coeff_zero]

end WeightPath

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

def weightPath (T : G.Torus r) (red : G.Reductive) (ha : a ≠ 0) (hw : T.Weight a v) :
    T.WeightPath a v := by
  have hv : v ∈ subgroupLie (⊤ : Subgroup (G.Point K)) := by
    intro b hb
    have he : b = 0 := G.separating_of_smooth red.smooth fun g => by rw [hb g trivial,map_zero]
    rw [he,map_zero]
  let h := T.formalPath le_top (red.connected K) hv hw
  exact ⟨h.choose.path ha,h.choose.scaled ha,fun b => by rw [h.choose.coeff,h.choose_spec]⟩

end
end CharTwo.AffineGroup.Torus
