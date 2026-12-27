import PhaseTwo.ManuscriptEarlySpecialScaleAction

/-! # Detection of the middle character on a nonreduced test algebra -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
open PhaseTwo.Orbit
variable [Infinite K] {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : (group K n).AlgebraAction B} {Y : (group K n).AlgebraAction C} {x y : B}
    {s k : ℕ}

open AddMonoidAlgebra

theorem ScalarWeight.disjoint (hn : ¬ n+1 ∣ k)
    (h : ScalarWeight X k x) (h' : ScalarWeight X 0 x) : x = 0 := by
  let D := ZMod (n+1)
  let Q := AddMonoidAlgebra B D
  let p : B →ₐ[K] Q := singleZeroAlgHom
  let u : Qˣ := ⟨single 1 1,single (-1) 1,
    by rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul];rfl,
    by rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,one_mul];rfl⟩
  have hu : u^(n+1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (single (1 : ZMod (n+1)) (1 : B))^(n+1) = 1
    rw [single_pow,nsmul_eq_mul,mul_one,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),one_pow]
    rfl
  have he := (h Q p u hu).symm.trans (h' Q p u hu)
  change (single (1 : ZMod (n+1)) (1 : B))^k * single 0 x = _ at he
  rw [pow_zero,one_mul,single_pow,nsmul_eq_mul,mul_one,one_pow,AddMonoidAlgebra.single_mul_single,add_zero,
    one_mul] at he
  have hz := congrArg (fun f : Q => f.coeff 0) he
  change (single (k : ZMod (n+1)) x).coeff 0 = (single (0 : ZMod (n+1)) x).coeff 0 at hz
  have hk : (k : ZMod (n+1)) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k (n+1)).mp hn
  rw [coeff_single,Finsupp.single_eq_of_ne hk.symm,coeff_single,Finsupp.single_eq_same] at hz
  exact hz.symm

end
end PhaseTwo.Manuscript.Special
