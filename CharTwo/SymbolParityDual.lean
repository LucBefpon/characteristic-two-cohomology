import CharTwo.SymbolParitySplit
import CharTwo.VertexMatrixConeJets

/-! # Detection by the infinitesimal sign in the dual numbers -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
open CharTwo.Symbol.Jets AffineGroup.DualTest

namespace Parity
variable (K : Type) [Field K] [CharP K 2]

def sign : rootsOfUnity 2 (Trunc K 2) :=
  rootsOfUnity.mkOfPowEq (1 + epsilon K) (by
    rw [AffineGroup.add_sq K,one_pow,pow_two (epsilon K),epsilon_square,add_zero])

theorem sign_ne : (sign K).val ≠ 1 := by
  intro he
  have hh : (1 : Trunc K 2) + epsilon K = 1 := congrArg Units.val he
  have hz := congrArg (DualTest.slope K K) (add_eq_left.mp hh)
  change DualTest.slope K K (cut K 2 Polynomial.X) = _ at hz
  rw [slope_cut,Polynomial.coeff_X_one,map_zero] at hz
  exact one_ne_zero hz

theorem sign_detects {m n : ℤ} : (sign K).val ^ m = (sign K).val ^ n ↔ m ≡ n [ZMOD 2] := by
  refine ⟨fun e => ?_,zeta_power _⟩
  by_contra hn
  have hp : m-n ≡ 1 [ZMOD 2] := by
    change m % 2 ≠ n % 2 at hn
    change (m-n) % 2 = 1 % 2
    omega
  have he := zeta_power (sign K) hp
  rw [zpow_sub,e,mul_inv_cancel,zpow_one] at he
  exact sign_ne K he.symm

end Parity

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)

theorem induced_weight_parity (i a : F.P) {m : d.nabla i} (hn : m ≠ 0)
    (hm : m ∈ d.schemeWeight (Induced.rep (G.separating_of_smooth red.smooth) d.weights i) a) :
    d.height a ≡ d.height i [ZMOD 2] :=
  (Parity.sign_detects K).mp (d.zeta_induced_weight red (Parity.sign K) i a hn hm)

end CharTwo.AffineGroup.Flag.Data
