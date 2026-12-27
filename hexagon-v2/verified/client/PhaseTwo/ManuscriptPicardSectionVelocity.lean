import PhaseTwo.ManuscriptPicardSectionFamily

/-!
# Differentiating regular functions along paths on the parameter space
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

theorem tangent_of_first [Infinite K] (p : R →ₐ[K] K) (w : K → R →ₐ[K] K)
    (h : ∀ a, ∃ c, First (fun t => w t a) (p a) c) :
    ∃ v : tangentSpace p, ∀ a, First (fun t => w t a) (p a) (v.val a) := by
  choose c hc using h
  let D : R →ₗ[K] K := {
    toFun := c
    map_add' := by
      intro a b
      apply (hc (a+b)).unique
      simp only [map_add]
      exact (hc a).add (hc b)
    map_smul' := by
      intro x a
      apply (hc (x • a)).unique
      simp only [map_smul,smul_eq_mul,RingHom.id_apply]
      simpa only [mul_zero,add_zero] using (First.constant x).mul (hc a) }
  refine ⟨⟨D,?_⟩,hc⟩
  intro a b
  change c (a*b) = p a * c b + p b * c a
  apply (hc (a*b)).unique
  simp only [map_mul]
  exact (hc a).mul (hc b)

def torusPath {r : ℕ} (s : Fin r → K) (t : K) : TorusPoints K r :=
  fun i => unitLine 1 (s i*t)

theorem torus_first {r : ℕ} (s : Fin r → K) (a : Lattice r) :
    ∃ d, First (fun t => (character a (torusPath s t) : K)) 1 d := by
  suffices ∀ S : Finset (Fin r), ∃ d,
      First (fun t => ((∏ i ∈ S, unitLine 1 (s i*t) ^ a i : Kˣ) : K)) 1 d from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Units.val_one]
    exact ⟨_,First.constant _⟩
  | @insert i S hi ih =>
    obtain ⟨b,hb⟩ := ih
    have hh := (scale_first (unitLine_power (a i)) (s i)).mul hb
    rw [one_mul] at hh
    simp only [Finset.prod_insert hi,Units.val_mul]
    exact ⟨_,hh⟩

theorem laurent_first {r : ℕ} (s : Fin r → K) (b : SplitMap.Laurent K r) :
    ∃ d, First (fun t => SplitMap.eval K (torusPath s t) b)
      (SplitMap.eval K (1 : TorusPoints K r) b) d := by
  induction b using AddMonoidAlgebra.induction_on with
  | of a =>
    obtain ⟨c,hc⟩ := torus_first s a
    simp only [AddMonoidAlgebra.of_apply,SplitMap.eval_single,one_smul]
    change ∃ d, First (fun t => (character a (torusPath s t) : K)) (character a (1 : TorusPoints K r) : K) d
    rw [character_one,Units.val_one]
    exact ⟨c,hc⟩
  | add a b ha hb =>
    obtain ⟨h,hh⟩ := ha
    obtain ⟨k,hk⟩ := hb
    simp only [map_add]
    exact ⟨_,hh.add hk⟩
  | smul c a ha =>
    obtain ⟨h,hh⟩ := ha
    simp only [map_smul,smul_eq_mul]
    exact ⟨_,(First.constant c).mul hh⟩

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
