import PhaseTwo.ResidualFactorPoints

/-!
# Squares of Laurent polynomials evaluated at lifted units
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

variable [CharP K 2]

theorem laurent_square (δ : Fin s → Bˣ) (L : SplitMap.Laurent K s) :
    ∃ g : B, ∀ {R : Type} [CommRing R] [Algebra K R] (y : N.Point R) (a : Fin s → Rˣ),
      evalUnits y δ = a^2 → y.eval g = (SplitMap.eval K a L)^2 := by
  induction L using AddMonoidAlgebra.induction_on with
  | of k =>
    refine ⟨((∏ i, δ i ^ k i : Bˣ) : B),?_⟩
    intro R _ _ y a ha
    rw [AddMonoidAlgebra.of_apply,SplitMap.eval_single,one_smul,← Units.val_pow_eq_pow_val]
    change ((Units.map y.eval.toRingHom.toMonoidHom (∏ i, δ i ^ k i) : Rˣ) : R) = _
    apply congrArg Units.val
    rw [map_prod,← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_zpow]
    change (evalUnits y δ i) ^ k i = (a i ^ k i)^2
    rw [ha,Pi.pow_apply,sq,sq,mul_zpow]
  | add u v hu hv =>
    obtain ⟨g,hg⟩ := hu
    obtain ⟨l,hl⟩ := hv
    refine ⟨g+l,?_⟩
    intro R _ _ y a ha
    rw [map_add,map_add,AffineGroup.add_sq K,hg y a ha,hl y a ha]
  | smul k u hu =>
    obtain ⟨g,hg⟩ := hu
    refine ⟨(k^2) • g,?_⟩
    intro R _ _ y a ha
    rw [map_smul,map_smul,hg y a ha,Algebra.smul_def,Algebra.smul_def,map_pow,mul_pow]

end
end PhaseTwo.Residual

