import CharTwo.SymbolFormalPath
import CharTwo.SymbolPathOrder

/-!
# Algebraization of equivariant formal paths

A regular function has finite torus support. Distinct indices on a
nonzero character line give distinct characters, hence only finitely
many coefficients can occur for each function. This recovers a
polynomial path from the formal one without approximation.
-/
namespace CharTwo.AffineGroup.Flag.FormalPath
open Polynomial CharTwo.Lattice Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {a : F.P} {B : Subgroup (G.Point K)}
    (f : F.FormalPath B a) (d : F.Data) (ha : a ≠ 0)

include d ha in
theorem finite (x : A) : Set.Finite {i | f.q i x ≠ 0} := by
  have hi : Function.Injective (jetWeight a) := by
    intro i j he
    exact Int.ofNat_injective (smul_left_injective ℤ (neg_ne_zero.mpr ha) he)
  apply ((d.diagonal_split.support x).finite_toSet.preimage hi.injOn).subset
  intro i hn
  by_contra hm
  apply hn
  have he := d.projectJet_eq (f.weight (i+1)) (p := f.q) (fun _ _ => rfl) i (by omega)
  rw [← he,Data.projectJet,LinearMap.comp_apply,
    show d.diagonal_split.proj (jetWeight a i) x = 0 from d.diagonal_split.zero_outside hm,
    map_zero]

include d ha in
theorem exists_polynomial (x : A) : ∃ p : K[X], ∀ i, p.coeff i = f.q i x := by
  let S := (f.finite d ha x).toFinset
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

def path (f : F.FormalPath B a) (d : F.Data) (ha : a ≠ 0) : G.Point K[X] := by
  let P (x : A) := (f.exists_polynomial d ha x).choose
  have he (x : A) (i : ℕ) : (P x).coeff i = f.q i x :=
    (f.exists_polynomial d ha x).choose_spec i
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

theorem coeff (x : A) (i : ℕ) : ((f.path d ha).eval x).coeff i = f.q i x :=
  (f.exists_polynomial d ha x).choose_spec i

theorem mem (hc : G.Closed (B : Set (G.Point K))) (z : K) :
    specializeAt z (f.path d ha) ∈ B := by
  apply hc.test
  intro x hx
  have he : (f.path d ha).eval x = 0 := poly_ext fun i => by
    rw [f.coeff,(f.jet (i+1)).vanishes i (by omega) x hx,coeff_zero]
  rw [specializeAt_eval,he,eval_zero]

theorem scaled : Path.Scaled F a (f.path d ha) := by
  constructor
  · apply Point.ext
    apply AlgHom.ext
    intro x
    rw [specializeAt_eval,← coeff_zero_eq_eval_zero,f.coeff,(f.jet 1).zero,Point.one_eval,
      Algebra.algebraMap_self_apply]
  intro t z
  let g := F.T.τ t
  apply Point.ext
  apply AlgHom.ext
  intro x
  have he : (f.path d ha).eval ((conjugate g⁻¹).pull x) =
      ((f.path d ha).eval x).comp (C (character a t : K) * X) := by
    apply poly_ext
    intro i
    rw [f.coeff,comp_C_mul_X_coeff,f.coeff,← G.diagonal_apply]
    unfold g
    rw [← map_inv,(f.weight (i+1)) i (by omega),jetWeight,character_smul,character_neg,
      character_inv,inv_inv,zpow_natCast,Units.val_pow_eq_pow_val,mul_comm]
  have hp : g * specializeAt z (f.path d ha) * g⁻¹ =
      (conjugate g⁻¹).point (specializeAt z (f.path d ha)) := by rw [conjugate_at,inv_inv]
  rw [hp,Hom.point_eval,specializeAt_eval,he,eval_comp,eval_mul,eval_C,eval_X,specializeAt_eval]

end
end CharTwo.AffineGroup.Flag.FormalPath
