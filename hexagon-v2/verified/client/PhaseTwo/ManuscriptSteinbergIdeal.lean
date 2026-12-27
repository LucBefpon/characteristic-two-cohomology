import PhaseTwo.ManuscriptSteinbergGenerate
import PhaseTwo.ManuscriptSteinbergCrossSection

/-! # The ideal of all trace equations from the fundamental characters and density -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

theorem tr_counit (ρ : G.Representation M) [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K M) :
    G.ε (PhaseTwo.Manuscript.ClassFunctions.trace ρ b) = (Fintype.card ι : K) := by
  have hm : G.ε (PhaseTwo.Manuscript.ClassFunctions.trace ρ b) =
      (ρ.pointMatrix b K (1 : G.Point K)).trace := by
    rw [PhaseTwo.Manuscript.ClassFunctions.trace,map_sum,Matrix.trace]
    rfl
  rw [hm,map_one,Matrix.trace_one]

def Detects (F : G.Flag) : Prop :=
  ∀ a : A, (∀ g t, (g * F.T.τ t * g⁻¹).eval a = 0) → a = 0

namespace Family
variable {D : System d} (V : Family D)

theorem generates_augmentation (f : A) (hf : f ∈ V.generated) :
    f - algebraMap K A (G.ε f) ∈ Ideal.span (Set.range V.χ) := by
  let I := Ideal.span (Set.range V.χ)
  let π := Ideal.Quotient.mkₐ K I
  let e := (Algebra.ofId K A).comp G.ε
  have h : V.generated ≤ AlgHom.equalizer π (π.comp e) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change π (V.rep i).tr = π (e (V.rep i).tr)
    rw [← sub_eq_zero,← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change (V.rep i).tr - algebraMap K A (G.ε (V.rep i).tr) ∈ _
    rw [Highest.tr,tr_counit,map_natCast]
    exact Ideal.subset_span ⟨i,rfl⟩
  have he : π f = π (e f) := h hf
  rw [← sub_eq_zero,← map_sub] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem generated_of_rep [Infinite K] (hd : Detects F) {p : F.P →₀ K} {f : A}
    (h : Represents F p f) : f ∈ V.generated := by
  obtain ⟨b,hb,he⟩ := V.generate_all p (h.invariant d)
  have ha := hd (f-b) (fun g t => by
    rw [map_sub,h.1,he.1,h.2,he.2,sub_self])
  rwa [sub_eq_zero.mp ha]

theorem trace_span [IsAlgClosed K] (hd : Detects F) :
    Ideal.span (Set.range V.χ) = traceIdeal G := by
  refine le_antisymm V.subset (Ideal.span_le.mpr ?_)
  rintro _ ⟨M,hM,hK,ρ,ι,hi,hdec,b,rfl⟩
  have h := V.generates_augmentation _
    (V.generated_of_rep hd (represents_trace ρ b d))
  rw [tr_counit,map_natCast] at h
  exact h

theorem point_of_detection [Algebra.FiniteType K A] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hd : Detects F) :
    Ideal.span (Set.range V.χ) = traceIdeal G ∧
      ∃ x : G.Point K, Power p x ∧ Depth.FullRank V.χ x.eval :=
  ⟨V.trace_span hd,V.point_of_span p (V.trace_span hd)⟩

end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
