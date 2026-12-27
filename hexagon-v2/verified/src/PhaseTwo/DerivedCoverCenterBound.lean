import PhaseTwo.DerivedCoverCenterRoot

/-!
# A uniform exponent on the scheme center and integrality of its coefficients
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

open CharTwo.PhaseTwo
variable {R : Type} [CommRing R] [Algebra K R] {r : ℕ}

open _root_.PhaseTwo.Rep

theorem torus_integral [Infinite K] (T : G.Torus r) (t : Fin r → Rˣ) {n : ℕ}
    (hn : 0 < n) (ht : ∀ b : CharTwo.Lattice r, (monomials t b).toMul ^ n = 1) (a : A) :
    IsIntegral K ((T.splitMap.hom R t).eval a) := by
  rw [T.splitMap.hom_eval]
  generalize T.splitMap.pull a = u
  induction u using AddMonoidAlgebra.induction_on with
  | of b =>
    rw [AddMonoidAlgebra.of_apply,SplitMap.eval_single,one_smul,← monomial_test]
    apply IsIntegral.of_pow hn
    rw [← Units.val_pow_eq_pow_val,ht,Units.val_one]
    exact isIntegral_one
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | smul c x hx => rw [map_smul]; exact hx.smul _

theorem torus_power (t : Fin r → Rˣ) {n : ℕ}
    (ht : ∀ b : CharTwo.Lattice r, (monomials t b).toMul ^ n = 1) : t^n = 1 := by
  funext i
  have h := ht (Pi.single i 1)
  rw [monomials_single] at h
  exact h

theorem root_power [Infinite K] {t : Fin F.rank → Rˣ}
    (ht : F.T.splitMap.hom R t ∈ Subgroup.center (G.Point R))
    {n : ℕ} (hv : ∀ a : F.P, ∃ v : Node d → ℤ, AC.rootSum d v = (n:ℤ) • a)
    (b : F.P) : (monomials t b).toMul ^ (2*n) = 1 := by
  obtain ⟨v,hv⟩ := hv b
  have he : (2:ℤ) • monomials t (AC.rootSum d v) = 0 := by
    rw [← map_zsmul,AC.rootSum,Finset.smul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_comm,map_zsmul,map_zsmul,center_root (node_root i) ht,smul_zero]
  rw [hv,map_zsmul,← mul_smul] at he
  have h := congrArg Additive.toMul he
  rw [toMul_zsmul,show (2:ℤ)*↑n = ((2*n : ℕ) : ℤ) by simp,zpow_natCast] at h
  exact h

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem center_bound (red : G.Reductive) (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ n : ℕ, 0 < n ∧ ∀ (R : Type) [CommRing R] [Algebra K R]
      (x : G.Point R), x ∈ Subgroup.center (G.Point R) →
        x^n = 1 ∧ ∀ a, IsIntegral K (x.eval a) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨n,hn,hv⟩ := root_multiple_pos (restriction_injective red hp d) rank.support
  have hp' : 0 < 2*n := by omega
  refine ⟨2*n,hp',?_⟩
  intro S _ _ x hx
  obtain ⟨t,rfl⟩ := centralizer_torus red F.maximal
    (x := x) (fun _ => (Subgroup.mem_center_iff.mp hx _).symm)
  have ht := root_power hx hv
  exact ⟨by rw [← map_pow,torus_power t ht,map_one],torus_integral F.T t hp' ht⟩

end
end PhaseTwo.DerivedCover

