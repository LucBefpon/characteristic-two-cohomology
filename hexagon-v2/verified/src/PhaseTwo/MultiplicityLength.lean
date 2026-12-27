import PhaseTwo.MultiplicityJets
import Mathlib.RingTheory.Length

/-!
# The Hilbert–Samuel function really is a length

The successive jet kernels are killed by the point ideal. Thus the
base-field and ring-module submodule lattices of each kernel agree.
Additivity of length then identifies the jet dimensions with lengths.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {m : Ideal R}

theorem length_of_scalar_action {M : Type} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] (h : ∀ r : R, ∃ c : K, ∀ x : M, r • x = c • x) :
    Module.length R M = Module.length K M := by
  let e : Submodule R M ≃o Submodule K M := {
    toFun p := p.restrictScalars K
    invFun p := {
      carrier := p
      zero_mem' := p.zero_mem
      add_mem' := p.add_mem
      smul_mem' r x hx := by
        obtain ⟨c,hc⟩ := h r
        change r • x ∈ p
        rw [hc]
        exact p.smul_mem _ hx }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Submodule.restrictScalars_le K }
  rw [Module.length,Module.length,WithBot.unbot_inj,Order.krullDim_eq_of_orderIso e]

theorem Rational.length_equal (hm : Rational K m) (q : ℕ) :
    Module.length R (R ⧸ m^q) = Module.length K (R ⧸ m^q) := by
  induction q with
  | zero => rw [pow_zero,Ideal.one_eq_top,Module.length_eq_zero,Module.length_eq_zero]
  | succ q ih =>
    let f := (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := m) q.le_succ)).toLinearMap
    let g := f.ker.subtype
    have hl : Module.length R f.ker = Module.length K f.ker := by
      apply length_of_scalar_action
      intro r
      obtain ⟨c,hc⟩ := hm r
      refine ⟨c,fun x => ?_⟩
      have hx := x.property
      apply Subtype.ext
      change r • x.val = c • x.val
      obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x.val
      rw [← hy] at hx ⊢
      have hy' : y ∈ m^q := (jetMap_zero (K := K) (m := m) q y).mp hx
      rw [← IsScalarTower.algebraMap_smul R c,← sub_eq_zero,← sub_smul]
      change Ideal.Quotient.mk _ ((r - algebraMap K R c) * y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem,pow_succ']
      exact Ideal.mul_mem_mul hc hy'
    have hinj : Function.Injective g := f.ker.subtype_injective
    have hsurj : Function.Surjective f := jetMap_surj K m q
    have hex : Function.Exact g f := LinearMap.exact_subtype_ker_map f
    rw [Module.length_eq_add_of_exact g f hinj hsurj hex,
      Module.length_eq_add_of_exact (g.restrictScalars K) (f.restrictScalars K) hinj hsurj hex,
      hl,ih]

theorem Rational.length [Algebra.FiniteType K R] (hm : Rational K m) (q : ℕ) :
    Module.length R (R ⧸ m^q) = finrank K (R ⧸ m^q) := by
  let := hm.finite q
  rw [hm.length_equal,Module.length_eq_finrank]

theorem Rational.hilbert_length [Algebra.FiniteType K R] (hm : Rational K m) (q : ℕ) :
    hilbertSamuel K m q = (Module.length R (R ⧸ m^q)).toNat := by
  rw [hm.length,ENat.toNat_natCast]
  rfl

end
end PhaseTwo.Multiplicity
