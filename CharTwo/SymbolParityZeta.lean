import CharTwo.SymbolParityLattice
import CharTwo.VertexSchemeTorusPoints

/-! # The restriction of twice the dual Weyl vector to μ₂ on arbitrary algebras -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem zeta_power (z : rootsOfUnity 2 R) {m n : ℤ} (hmn : m ≡ n [ZMOD 2]) :
    z.val ^ m = z.val ^ n := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp hmn
  have hz : z.val ^ (2 : ℤ) = 1 := by
    exact (zpow_natCast z.val 2).trans z.property
  rw [← div_eq_one,div_eq_mul_inv,← zpow_sub,show m-n = 2*(-c) by omega,zpow_mul,hz,one_zpow]

variable [Infinite K] (d : F.Data)

def zetaChart (R : Type) [CommRing R] : rootsOfUnity 2 R →* (Fin F.rank → Rˣ) where
  toFun z i := z.val ^ d.twiceRho i
  map_one' := funext fun _ => one_zpow _
  map_mul' _ _ := funext fun _ => mul_zpow _ _ _

def zetaTorus (R : Type) [CommRing R] [Algebra K R] :
    rootsOfUnity 2 R →* (Hull.scheme F.T.τ.range).Point R :=
  (F.T.chartEquiv R).symm.toMonoidHom.comp (d.zetaChart R)

/-- The natural homomorphism given by 2ρ∨ on the group scheme μ₂. -/
def zeta (R : Type) [CommRing R] [Algebra K R] : rootsOfUnity 2 R →* G.Point R :=
  (Hull.incl F.T.τ.range).point.comp (d.zetaTorus R)

theorem zetaTorus_chart (z : rootsOfUnity 2 R) :
    F.T.chartOn R (d.zetaTorus R z) = fun i => z.val ^ d.twiceRho i :=
  (F.T.chartEquiv R).apply_symm_apply _

theorem zeta_natural (f : R →ₐ[K] S) (z : rootsOfUnity 2 R) :
    Point.extend f (d.zeta R z) = d.zeta S (restrictRootsOfUnity f 2 z) := by
  have ht : Point.extend f (d.zetaTorus R z) = d.zetaTorus S (restrictRootsOfUnity f 2 z) := by
    apply F.T.chartOn_injective
    funext i
    rw [F.T.chartOn_natural,d.zetaTorus_chart,d.zetaTorus_chart,map_zpow]
    rfl
  exact congrArg (Hull.incl F.T.τ.range).point ht

theorem zetaTorus_eval (z : rootsOfUnity 2 R) (a : F.P) :
    (d.zetaTorus R z).eval (F.T.characterCoord a) = ((z.val ^ d.height a : Rˣ) : R) := by
  rw [F.T.chartOn_eval,d.zetaTorus_chart]
  apply congrArg Units.val
  simp only [height,Lattice.pair,← zpow_mul,mul_comm (d.twiceRho _)]
  induction (Finset.univ : Finset (Fin F.rank)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

theorem zeta_even (z : rootsOfUnity 2 R) {a : F.P} (ha : Even (d.height a)) :
    (d.zetaTorus R z).eval (F.T.characterCoord a) = 1 := by
  rw [d.zetaTorus_eval,zeta_power z (show d.height a ≡ 0 [ZMOD 2] by
    rw [Int.modEq_iff_dvd,zero_sub,dvd_neg]; exact even_iff_two_dvd.mp ha),zpow_zero,Units.val_one]

end CharTwo.AffineGroup.Flag.Data
