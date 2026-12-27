import PhaseTwo.ManuscriptEarlyKoszulHighTag
import PhaseTwo.ManuscriptEarlyKoszulDescend

/-! # Linearity after a sufficiently large twist -/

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

theorem high_stage (red : G.Reductive) (S : Series d R) (q : d.SectionData)
    (hf : Stage R n f) (hμ : d.Dominant μ) :
    ∃ N, ∀ t ≥ N, At f (S.twist q (ray d μ t)) n 0 := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (tagged_finite red S q hμ f)
  choose N hN using fun i : s => high_tag red hμ hf (hs i.property)
  refine ⟨∑ i, N i,?_⟩
  intro t ht a ha x hx
  have hig (v) (hv : v ∈ (s : Set (Ambient A X))) : TrivialInDegree S q μ f n t v := by
    let i : s := ⟨v,hv⟩
    exact hN i t ((Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans ht)
  have hm : tag (a,t) x ∈ Submodule.span (S.family q μ).sums (s : Set (Ambient A X)) := by
    rw [← he]
    exact Submodule.subset_span ⟨a,t,x,hx,rfl⟩
  have hh := trivial_in_degree_span hig hm a (by omega) 1
  rwa [one_smul,value_tag] at hh

theorem high_linear (red : G.Reductive) (S : Series d R) (q : d.SectionData)
    (hμ : d.Dominant μ) (hprev : ∀ j < n, AllTwists S q j) :
    ∃ N, ∀ t ≥ N, Linear (S.twist q (ray d μ t)) n 0 := by
  have hn (j) (hj : j < n) : Next R j := (hprev j hj).next
  obtain ⟨X,Y,f,hf⟩ := Next.exists hn
  obtain ⟨N,hN⟩ := high_stage red S q hf hμ
  refine ⟨N,?_⟩
  intro t ht j hj U V k hk
  rcases hj.eq_or_lt with rfl | h
  · exact S.same hk hf (hN t ht)
  · exact hprev j h _ (ray_dom red hμ t) j le_rfl k hk

end
end PhaseTwo.Manuscript.Koszul
