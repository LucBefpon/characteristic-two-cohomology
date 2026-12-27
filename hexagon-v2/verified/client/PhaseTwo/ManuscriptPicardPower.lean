import PhaseTwo.ManuscriptPicardConnected
import CharTwo.VertexMatrixConeLinear

/-!
# The power-order definition of the full unipotent locus

For an arbitrary affine group of finite type in characteristic p, a
faithful matrix representation recognizes unipotence. The bound on the
exponent is independent of the extension field.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

def Power (p : ℕ) (g : G.Point T) : Prop := ∃ n : ℕ, g^(p^n : ℕ) = 1

theorem Power.one (p : ℕ) : Power p (1 : G.Point T) := ⟨0,one_pow _⟩

theorem Power.map {g : H.Point T} (h : Power p g) (π : H.Hom G) :
    Power p (π.point g) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [← map_pow,hn,map_one]⟩

theorem Power.conjugate {g : G.Point T} (h : Power p g) (x : G.Point T) :
    Power p (x*g*x⁻¹) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [conj_pow,hn,mul_one,mul_inv_cancel]⟩

theorem Power.extend {g : G.Point R} (h : Power p g) (f : R →ₐ[K] T) :
    Power p (Point.extend f g) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [← map_pow,hn,map_one]⟩

variable [Fact p.Prime] [CharP K p]

include K in
theorem difference_power {D : Type} [Ring D] [Algebra K D] (a : D) (n : ℕ) :
    (a-1)^(p^n : ℕ) = a^(p^n : ℕ)-1 := by
  nontriviality D
  let := charP_of_injective_algebraMap (algebraMap K D).injective p
  rw [sub_pow_char_pow_of_commute p n (Commute.one_right a),one_pow]

variable {V : Type} [AddCommGroup V] [Module K V] {ρ : G.Representation V}

theorem nilpotent_iff (hρ : ρ.MatrixEmbedding) (g : G.Point T) :
    IsNilpotent (ρ.onTest T g - 1) ↔ Power p g := by
  constructor
  · rintro ⟨n,hn⟩
    have hle : n ≤ p^n := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
    have he := pow_eq_zero_of_le hle hn
    rw [difference_power (K := K) (ρ.onTest T g) n,← map_pow,sub_eq_zero] at he
    exact ⟨n,hρ.faithful (he.trans (map_one _).symm)⟩
  rintro ⟨n,hn⟩
  exact ⟨p^n,by rw [difference_power (K := K) (ρ.onTest T g) n,← map_pow,hn,map_one,sub_self]⟩

theorem matrix_bound [Module.Finite K V] (hρ : ρ.MatrixEmbedding) {g : G.Point L}
    (hg : Power p g) : g^(p^(Module.finrank K V) : ℕ) = 1 := by
  have hnil := (nilpotent_iff hρ g).mpr hg
  let n := Module.finrank K V
  let a := ρ.onTest L g - 1
  have hle : Module.finrank L (⊤ : Submodule L (L ⊗[K] V)) ≤ p^n := by
    rw [finrank_top,Module.finrank_baseChange]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
  have he : a^(p^n : ℕ) = 0 := LinearMap.ext fun x =>
    Vertex.nilpotent_dim hnil _ _ le_top hle x Submodule.mem_top
  dsimp only [a] at he
  rw [difference_power (K := K) (ρ.onTest L g) n,← map_pow,sub_eq_zero] at he
  exact hρ.faithful (he.trans (map_one _).symm)

theorem uniform (p : ℕ) [Fact p.Prime] [CharP K p] (G : AffineGroup K A)
    [Algebra.FiniteType K A] :
    ∃ n : ℕ, ∀ (L : Type) [Field L] [Algebra K L] (g : G.Point L),
      Power p g → g^(p^n : ℕ) = 1 := by
  obtain ⟨V,_,ρ,hρ,_⟩ := G.closed_linear_realization
  exact ⟨Module.finrank K V,fun _ _ _ _ h => matrix_bound hρ h⟩

end PhaseTwo.ManuscriptPicard.Unipotent
