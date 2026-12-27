import PhaseTwo.ManuscriptEarlyKoszulPowers

/-! # Annihilation in the direction of iterated Frobenius -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

def direction (d : F.Data) (μ : F.P) := d.rootSum + (3:ℕ) • μ
def ray (d : F.Data) (μ : F.P) (n : ℕ) := μ + n • direction d μ

theorem direction_pos (red : G.Reductive) (hμ : d.Dominant μ) {a : F.P} (ha : a ∈ d.roots) :
    0 < Lattice.pair (direction d μ) (d.coroot a) := by
  rw [direction,add_pair]
  apply add_pos_of_pos_of_nonneg _ (dom_mul hμ 3 a ha)
  rw [Data.rootSum,sum_pair]
  exact (d.parity red).signed.strictly_dominant ha

theorem direction_dom (red : G.Reductive) (hμ : d.Dominant μ) :
    d.Dominant (direction d μ) := fun _ ha => (direction_pos red hμ ha).le

theorem ray_dom (red : G.Reductive) (hμ : d.Dominant μ) (n : ℕ) :
    d.Dominant (ray d μ n) := dominant_add hμ (dom_mul (direction_dom red hμ) n)

theorem direction_large (red : G.Reductive) (hμ : d.Dominant μ) (ν : F.P) :
    ∃ m : ℕ, d.Dominant (m • direction d μ - ν) := by
  let n := ∑ a ∈ d.roots, (Lattice.pair ν (d.coroot a)).natAbs
  refine ⟨n,fun a ha => ?_⟩
  have hi : (Lattice.pair ν (d.coroot a)).natAbs ≤ n :=
    Finset.single_le_sum (f := fun b => (Lattice.pair ν (d.coroot b)).natAbs)
      (fun _ _ => Nat.zero_le _) ha
  have hp := direction_pos red hμ ha
  have hl : (n : ℤ) ≤ (n : ℤ) * Lattice.pair (direction d μ) (d.coroot a) :=
    le_mul_of_one_le_right (by omega) (by omega)
  rw [sub_pair,← natCast_zsmul,smul_pair]
  omega

omit [Fintype I] in
theorem Series.evaluates (S : Series d R) (red : G.Reductive) : Evaluates R G.ε := by
  intro a ha c
  have hm := principalMinor_spec red F d _ (S.dominant ha)
  rw [S.piece ha]
  refine ⟨_,Submodule.smul_mem _ c (hm.induced (d := d) (G.separating_of_smooth red.smooth)),?_⟩
  rw [map_smul,hm.norm,smul_eq_mul,mul_one]

theorem ann_large (red : G.Reductive) (S : Series d R) (q : d.SectionData)
    (hf : Stage R n f) (ha : (n:ℤ) < size a) (hμ : d.Dominant μ) :
    ∃ m : ℕ, d.inducedSpace (m • direction d μ) ≤ ann S q f a (m • direction d μ) := by
  let := red.domain
  obtain ⟨ν,u,hν,hu,he,hk⟩ := (S.evaluates red).denominator S q hf ha
  have hne : ann S q f a ν ≠ ⊥ := by
    intro hz
    have hh : u ∈ ann S q f a ν := ⟨hu,hk⟩
    rw [hz,Submodule.mem_bot] at hh
    exact he (by rw [hh,map_zero])
  obtain ⟨r,_,hr⟩ := ann_power red hf hν hne
  obtain ⟨m,hm⟩ := direction_large red hμ (r • ν)
  refine ⟨m,?_⟩
  have hh := (mult_le hr le_rfl).trans (ann_mul S q f a (r • ν) (m • direction d μ - r • ν))
  rwa [multiplication red d (dom_mul hν r) hm,add_sub_cancel] at hh

end
end PhaseTwo.Manuscript.Koszul
