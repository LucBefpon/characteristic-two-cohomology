import PhaseTwo.ManuscriptEarlyKoszulUniform

/-! # The section ideal annihilating the cycle quotient -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

def ann (S : Series d R) (q : d.SectionData) (f : Arrow R X Y) (a : D I) (ν : F.P) :
    Submodule K A where
  carrier := {u | u ∈ d.inducedSpace ν ∧ Kills S q f a ν u}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => by rw [zero_smul];exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨Submodule.add_mem _ hu hv,fun μ x hx => by
      rw [add_smul];exact Submodule.add_mem _ (hu' μ x hx) (hv' μ x hx)⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨Submodule.smul_mem _ c hu,fun μ x hx => by
      rw [smul_assoc];exact Submodule.smul_mem _ _ (hu' μ x hx)⟩

theorem ann_le (S : Series d R) (q : d.SectionData) (f : Arrow R X Y) (a : D I) (ν : F.P) :
    ann S q f a ν ≤ d.inducedSpace ν := fun _ h => h.1

theorem ann_mul (S : Series d R) (q : d.SectionData) (f : Arrow R X Y) (a : D I) (μ ν : F.P) :
    ann S q f a μ * d.inducedSpace ν ≤ ann S q f a (μ+ν) := by
  intro z hz
  refine Submodule.mul_induction_on hz ?_ (fun _ _ => Submodule.add_mem _)
  intro x hx y hy
  refine ⟨inducedSpace_mul hx.1 hy,?_⟩
  intro β w hw
  rw [mul_comm,mul_smul,add_comm μ,add_assoc]
  exact good_mul hy (hx.2 β w hw)

theorem ann_stable (hf : Stage R n f) (g : G.Point K) {u : A}
    (hu : u ∈ ann S q f a ν) : G.regularL g u ∈ ann S q f a ν :=
  ⟨d.inducedSpace_stable _ _ _ hu.1,Kills.rotate hf hu.2 g⟩

theorem ann_highest (hf : Stage R n f) (hne : ann S q f a ν ≠ ⊥)
    {r : A} (hr : F.Minor ν r) : r ∈ ann S q f a ν := by
  have h₀ := q.parameters.contracts q.positive
  obtain ⟨_,w,hw,hn,hh⟩ := d.regular_split.highest q.big.up
    (fun g _ h => ann_stable hf g h)
    (fun _ h => d.regular_split.bound (inducedSpace_level q.big h₀ ν
      (ann_le S q f a ν h))) hne
  have he : w = G.ε w • r := by
    have hm := hr.induced (d := d) q.separates
    refine upper_ext q hw.1 (Submodule.smul_mem _ _ hm) ?_
    intro g hg
    rw [map_smul,smul_eq_mul,show g.eval r = 1 from SectionData.on_upper_minor hr g hg,mul_one]
    have hg' := congrArg G.ε (hh.2 g⁻¹ (unipotents_inv hg))
    rwa [← G.regular_one (G.regularL g⁻¹ w),G.regular_left,inv_inv,mul_one,G.regular_apply] at hg'
  have hc : G.ε w ≠ 0 := by
    intro h
    apply hn
    exact he.trans (by rw [h,zero_smul])
  have ht := Submodule.smul_mem (ann S q f a ν) (G.ε w)⁻¹ hw
  have eq : (G.ε w)⁻¹ • w = r := by
    conv_lhs => arg 2;rw [he]
    rw [smul_smul,inv_mul_cancel₀ hc,one_smul]
  rwa [eq] at ht

end
end PhaseTwo.Manuscript.Koszul
