import CharTwo.SymbolSubgroupJet
import CharTwo.SymbolRelativeDensity

/-!
# Smoothness of reduced connected subgroups at the identity

After lifting at the generic point and translating back, the lower
coefficients are already in the ground field. The top coefficient
equations are affine linear. Projecting the larger field onto the
ground field gives the desired lift.
-/
namespace CharTwo.AffineGroup.SubgroupJet
open Symbol.Jets
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {B : Subgroup (G.Point K)}
    {n : ℕ} {q : ℕ → A →ₗ[K] K}

theorem lift (h : SubgroupJet B n q) (hc : G.Connected (B : Set (G.Point K))) (hn : 0 < n) :
    ∃ p : ℕ → A →ₗ[K] K, SubgroupJet B (n+1) p ∧ ∀ i, i < n → p i = q i := by
  let _ := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let _ : I.IsPrime := hc.prime
  let R := A ⧸ I
  let L := FractionRing R
  let η : G.Point L := ⟨(IsScalarTower.toAlgHom K R L).comp (Ideal.Quotient.mkₐ K I)⟩
  have hη (a : A) : η.eval a = 0 ↔ a ∈ I := by
    change algebraMap R L (Ideal.Quotient.mk I a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R L),Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨y,hy,he⟩ := (h.atField_in L).lift_at_one hn η hη (h.atField_center L hn)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have hs (c : K) : u (algebraMap K L c) = c := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hu,smul_eq_mul,mul_one]
  let p (i : ℕ) := u.comp ((read K L (n+1) i).comp y.eval.toLinearMap)
  have lower (i : ℕ) (hi : i < n) (a : A) :
      read K L (n+1) i (y.eval a) = algebraMap K L (q i a) := by
    rw [← read_truncate hi,← Point.extend_eval,he,h.read_atField L i hi]
  have hp (i : ℕ) (hi : i < n) : p i = q i := by
    apply LinearMap.ext
    intro a
    change u (read K L (n+1) i (y.eval a)) = q i a
    rw [lower i hi,hs]
  refine ⟨p,⟨fun a => by rw [hp 0 hn,h.zero],?_,?_,?_⟩,hp⟩
  · intro i hi
    change u (read K L (n+1) i (y.eval 1)) = _
    rw [map_one,read_one hi]
    split
    · exact hu
    · exact map_zero _
  · intro i hi a b
    change u (read K L (n+1) i (y.eval (a*b))) = _
    rw [map_mul,read_mul hi,map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_antidiagonal.mp hj
    rcases (show j.1 < n ∨ j.2 < n by omega) with h₁|h₂
    · rw [lower _ h₁,← Algebra.smul_def,map_smul,smul_eq_mul,hp _ h₁]
      rfl
    · rw [lower _ h₂,mul_comm _ (algebraMap K L _),← Algebra.smul_def,map_smul,
        smul_eq_mul,hp _ h₂,mul_comm]
      rfl
  · intro i _ a ha
    change u (read K L (n+1) i (y.eval a)) = 0
    rw [hy _ ha,map_zero,map_zero]

end
end CharTwo.AffineGroup.SubgroupJet
