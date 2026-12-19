import CharTwo.SymbolParityScheme
import CharTwo.SymbolParityCorollary

/-! # Restriction of the actual coactions along ζ -/
noncomputable section
namespace CharTwo
set_option autoImplicit false
open scoped TensorProduct

namespace MuTwo
open Algebra.TensorProduct
variable (K : Type) [Field K]

theorem t_groupLike : (group K).GroupLike (t K) := by
  constructor
  · exact eval_t K (1 : rootsOfUnity 2 K)
  let p : rootsOfUnity 2 (Coord K ⊗[K] Coord K) := chart K _ includeLeft
  let q : rootsOfUnity 2 (Coord K ⊗[K] Coord K) := chart K _ includeRight
  refine (eval_t K (p*q)).trans ?_
  change (t K ⊗ₜ[K] 1) * (1 ⊗ₜ[K] t K) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

variable [CharP K 2]
theorem t_ne_one : t K ≠ 1 := by
  intro h
  apply AffineGroup.Flag.Data.Parity.sign_ne K
  apply Units.ext
  rw [← eval_t K,h,map_one,Units.val_one]

theorem t_pow_eq (m n : ℕ) : (t K)^m = (t K)^n ↔ m % 2 = n % 2 := by
  have hm (q : ℕ) : (t K)^q = (t K)^(q % 2) :=
    AffineGroup.Flag.Data.mu_two_mod (points K _ (group K).generic) q
  rw [hm m,hm n]
  refine ⟨fun h => ?_,fun e => by rw [e]⟩
  have h₀ : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have h₁ : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h₀ with hm'|hm' <;> rcases h₁ with hn'|hn' <;> rw [hm',hn'] at h ⊢
  · rw [pow_zero,pow_one] at h
    exact False.elim (t_ne_one K h.symm)
  · rw [pow_zero,pow_one] at h
    exact False.elim (t_ne_one K h)

end MuTwo

namespace AffineGroup.Flag.Data
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

theorem zeta_coact [Infinite K] (V : G.Representation M) (m : M) (q : ℕ)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] (z : rootsOfUnity 2 R),
      V.onTest R (d.zeta R z) (1 ⊗ₜ[K] m) = ((z.val ^ q : Rˣ) : R) ⊗ₜ[K] m) :
    TensorProduct.map LinearMap.id d.zetaHom.pull.toLinearMap (V.coact m) =
      m ⊗ₜ[K] ((MuTwo.t K)^(q % 2)) := by
  let x := (MuTwo.group K).generic
  have ht := h _ (MuTwo.points K _ x)
  rw [← d.zetaHom_point,Representation.onTest_tmul,one_smul,
    Units.val_pow_eq_pow_val,mu_two_mod] at ht
  apply (TensorProduct.comm K M (MuTwo.Coord K)).injective
  rw [TensorProduct.comm_tmul]
  exact ht

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)

theorem zeta_cup_coact (q : ℕ) {m : Untwist K G.H} (hm : m ∈ Untwist.sub (G.Hq q)) :
    TensorProduct.map LinearMap.id d.zetaHom.pull.toLinearMap
        ((G.cupUntwist red.smooth).rep.coact m) = m ⊗ₜ[K] ((MuTwo.t K)^(q % 2)) :=
  d.zeta_coact _ _ _ (fun _ _ _ z => d.zeta_cup_tmul red q z hm)

theorem zeta_ext_coact (q : ℕ) {m : Untwist K G.FirstExt}
    (hm : m ∈ Untwist.sub (G.FirstExtq q)) :
    TensorProduct.map LinearMap.id d.zetaHom.pull.toLinearMap
        ((G.extUntwist red.smooth).rep.coact m) = m ⊗ₜ[K] ((MuTwo.t K)^(q % 2)) :=
  d.zeta_coact _ _ _ (fun _ _ _ z => d.zeta_ext_tmul red q z hm)

include red in
theorem zetaHom_independent {J : G.Flag} (e : J.Data) : d.zetaHom = e.zetaHom := by
  apply Hom.generic_ext
  rw [d.zetaHom_point,e.zetaHom_point,d.zeta_independent red e]

include red in
theorem zetaHom_central {R : Type} [CommRing R] [Algebra K R] (x : (MuTwo.group K).Point R) :
    d.zetaHom.point x ∈ Subgroup.center (G.Point R) := by
  rw [d.zetaHom_point]
  exact d.zeta_central red _

end AffineGroup.Flag.Data
end CharTwo
