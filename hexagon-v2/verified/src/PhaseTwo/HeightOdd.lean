import PhaseTwo.HeightTransport
import PhaseTwo.HeightConjugate
import CharTwo.VertexCentralCharacter

/-!
# Transporting odd torsion across the nonreduced overlap

The two embeddings of the algebraic closure in a local factor of
the tensor square differ by an automorphism and an infinitesimal
displacement. A single conjugation corrects both effects on odd torsion.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

open CharTwo.Lattice
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : (G.extendField L).Flag} (d : F.Data)

def toral (t : Lˣ) : (G.extendField L).Point L :=
  F.T.τ (cocharacter d.twiceRho t)

theorem transfer_comp (k : L →ₐ[K] T) (σ : L →ₐ[K] L) (p : (G.extendField L).Point L) :
    transfer G k (transfer G σ p) = transfer G (k.comp σ) p := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [transfer_eval,transfer_eval,transfer_eval]
  rfl

def Torsion (t : Lˣ) : Prop := ∃ n : ℕ, Odd n ∧ t^n = 1

omit [Algebra K L] in
theorem torsion_cocharacter {r : ℕ} (a : Lattice r) {t : Lˣ} (ht : Torsion t) :
    ∃ n : ℕ, Odd n ∧ cocharacter a t ^ n = 1 := by
  obtain ⟨n,hn,he⟩ := ht
  refine ⟨n,hn,?_⟩
  rw [← cocharacter_pow,he]
  funext i
  exact one_zpow _

omit [Algebra K L] in
theorem torsion_zpow {t : Lˣ} (ht : Torsion t) (j : ℤ) :
    ∃ n : ℕ, Odd n ∧ (↑(t^j) : L)^n = 1 := by
  obtain ⟨n,hn,he⟩ := ht
  refine ⟨n,hn,?_⟩
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,
    zpow_natCast,he,one_zpow,Units.val_one]

variable [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    [Normal K L] [IsLocalRing T] [Ring.KrullDimLE 0 T]

theorem match_odd (red : G.Reductive) (g : L →ₐ[K] T) :
    ∃ u : (G.extendField L).Point T, ∀ t : Lˣ, Torsion t →
      ∃ s : Lˣ, u * transfer G g (toral d s) * u⁻¹ = base T (toral d t) ∧
        ∀ j : ℤ, g (↑(s^j) : L) = algebraMap L T (↑(t^j) : L) := by
  obtain ⟨σ,hσ⟩ := Scalar.nearby_twist g
  let k := g.comp σ.symm.toAlgHom
  have hk : Nearby k := by
    constructor
    intro c
    change g (σ.symm c) - algebraMap L T c ∈ nilradical T
    simpa only [AlgEquiv.apply_symm_apply] using hσ (σ.symm c)
  obtain ⟨b,hb⟩ := HeightConjugate.exists_conjugator red d σ
  obtain ⟨a,ha⟩ := hk.matches F.T
  refine ⟨a * transfer G k b,fun t ht => ?_⟩
  let s := Units.map σ.symm.toAlgHom.toRingHom.toMonoidHom t
  have hs : Units.map σ.toAlgHom.toRingHom.toMonoidHom s = t :=
    Units.ext (σ.apply_symm_apply (t : L))
  have hm : k.comp σ.toAlgHom = g := AlgHom.ext fun x =>
    congrArg g (σ.symm_apply_apply x)
  have hb' : b * transfer G σ.toAlgHom (toral d s) * b⁻¹ = toral d t := by
    rw [← hs] at ⊢
    exact hb s
  have hf := congrArg (transfer G k) hb'
  rw [map_mul,map_mul,map_inv,transfer_comp,hm] at hf
  refine ⟨s,?_,fun j => ?_⟩
  · have ha' : a * transfer G k (toral d t) * a⁻¹ = base T (toral d t) :=
      ha ⟨_,torsion_cocharacter d.twiceRho ht⟩
    rw [← ha',← hf,mul_inv_rev]
    simp only [mul_assoc]
  obtain ⟨n,hn,he⟩ := torsion_zpow ht j
  have hs' : g (↑(s^j) : L) = k (↑(t^j) : L) := by
    unfold s
    rw [← map_zpow]
    rfl
  exact hs'.trans (hk.same_odd hn he)

end
end PhaseTwo.HeightField
