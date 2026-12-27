import PhaseTwo.ToralRank
import PhaseTwo.ResidualProductSquares

/-! # Laurent generators in a square-bounded extension -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B}
  {D : M.Flag} {dM : D.Data} {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
variable {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] {r : ℕ}
open CharTwo.Degree


def word (t : Fin r → Tˣ) (a : CharTwo.Lattice r) : Tˣ := ∏ i, t i ^ a i

theorem word_add (t : Fin r → Tˣ) (a b : CharTwo.Lattice r) :
    word t (a+b) = word t a * word t b := by
  simp only [word,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem word_zero (t : Fin r → Tˣ) : word t 0 = 1 := by simp [word]

theorem word_single (t : Fin r → Tˣ) (i : Fin r) : word t (unitVector i) = t i := by
  rw [word,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [unitVector,Pi.single_eq_same,zpow_one]
  intro j _ hji
  rw [unitVector,Pi.single_eq_of_ne hji,zpow_zero]

theorem word_neg (t : Fin r → Tˣ) (a : CharTwo.Lattice r) : word t (-a) = (word t a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← word_add,neg_add_cancel,word_zero]

theorem word_natural (f : T →ₐ[K] R) (t : Fin r → Tˣ) (a : CharTwo.Lattice r) :
    Units.map f.toRingHom.toMonoidHom (word t a) =
      word (fun i => Units.map f.toRingHom.toMonoidHom (t i)) a := by
  rw [word,word,map_prod]
  exact Finset.prod_congr rfl fun _ _ => map_zpow _ _ _

theorem character_push {q : ℕ} (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice q)
    (a : CharTwo.Lattice q) (t : Fin r → Kˣ) :
    character a (pushUnits K f t) = word t (torusDual f a) := by
  rw [character,word]
  simp only [pushUnits_apply,← Finset.prod_zpow,← zpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => zpow_total _ _

def Generates (L : Subalgebra K T) (t : Fin r → Tˣ) : Prop :=
  ∀ M : Subalgebra K T, L ≤ M → (∀ a, (word t a).val ∈ M) → ∀ x, x ∈ M

def Recovered (L : Subalgebra K T) (x : T) : Prop :=
  ∃ b ∈ L, b ≠ 0 ∧ x*b ∈ L

variable {L : Subalgebra K T} {x y : T}

theorem Recovered.mul [IsDomain T] (hx : Recovered L x) (hy : Recovered L y) : Recovered L (x*y) := by
  obtain ⟨a,ha,hne,h⟩ := hx
  obtain ⟨b,hb,hne',k⟩ := hy
  exact ⟨a*b,L.mul_mem ha hb,mul_ne_zero hne hne',by rw [mul_mul_mul_comm]; exact L.mul_mem h k⟩

theorem Recovered.of_mem (hx : x ∈ L) [Nontrivial T] : Recovered L x :=
  ⟨1,L.one_mem,one_ne_zero,by rw [mul_one]; exact hx⟩

theorem Recovered.congr [IsDomain T] {t : Fin r → Tˣ} {a b : CharTwo.Lattice r}
    (hsq : ∀ z : T, z^2 ∈ L) (ha : Recovered L (word t a).val) (hab : reduce a = reduce b) :
    Recovered L (word t b).val := by
  have h : reduce (b-a) = 0 := by rw [reduce_sub,hab,sub_self]
  obtain ⟨c,hc⟩ := (reduce_zero _).mp h
  rw [sub_eq_iff_eq_add.mp hc,word_add,word_add,Units.val_mul,Units.val_mul,← sq]
  exact (Recovered.of_mem (hsq _)).mul ha

end
end PhaseTwo.Toral
