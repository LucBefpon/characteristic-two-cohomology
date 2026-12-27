import PhaseTwo.SpanTorus

/-! # The tangent space of the full reduced involution locus -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC


def nullSpan (G : AffineGroup K A) : Submodule K G.lie :=
  Submodule.span K {v : G.lie | G.rsq v = 0}

def Stable (G : AffineGroup K A) (W : Submodule K G.lie) : Prop :=
  ∀ (x : G.Point K) {v : G.lie}, v ∈ W → localAd x v ∈ W

def RootVectors (p : d.RootGroups) (W : Submodule K G.lie) : Prop :=
  ∀ a (ha : a ∈ d.roots), (p.root a ha).plus.vector ∈ W ∧ (p.root a ha).minus.vector ∈ W

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem null_stable (G : AffineGroup K A) : Stable G (nullSpan G) := by
  intro x v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span (show G.rsq (localAd x y) = 0 by rw [localAd_sq,hy,map_zero])
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem identity_stable {S : Set (G.Point K)}
    (hs : ∀ g : G.Point K, ∀ x ∈ S, g*x*g⁻¹ ∈ S) : Stable G (atIdentity S) := by
  intro g v hv f hf
  rw [localAd,Hom.tangent_apply]
  exact hv _ (fun x hx => by rw [localAd_pull]; exact hf _ (hs g x hx))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem involution_stable (G : AffineGroup K A) : Stable G (involutionTangent G) := by
  apply identity_stable
  intro g x hx
  change x ^ 2 = 1 at hx
  change (g*x*g⁻¹)^2 = 1
  change (MulAut.conj g x)^2 = 1
  rw [← map_pow,hx,map_one]

theorem null_roots (p : d.RootGroups) : RootVectors p (nullSpan G) := by
  intro a ha
  exact ⟨Submodule.subset_span (p.root a ha).plus.vector_square,
    Submodule.subset_span (p.root a ha).minus.vector_square⟩

variable {W : Submodule K G.lie} {p : d.RootGroups}

omit [Algebra.FiniteType K A] in
theorem RootVectors.coroot (h : RootVectors p W) (hs : Stable G W) (ha : a ∈ d.roots) :
    (p.root a ha).corootTangent ∈ W := by
  obtain ⟨hp,hm⟩ := h a ha
  exact W.add_mem (W.add_mem (hs _ hp) (hs _ hm)) hp

theorem RootVectors.contains (h : RootVectors p W) (hs : Stable G W)
    (red : G.Reductive) (hp : p.RootSpaces) : involutionTangent G ≤ W := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  intro v hv
  apply d.weightProj_induction
  intro a
  have hw := d.weightProj_weight a v
  by_cases ha : a = 0
  · rw [ha] at hw ⊢
    have hv' : d.weightProj 0 v ∈ involutionTangent G :=
      d.adSplit.proj_mem (S := involutionTangent G) (fun t _ _ ht => involution_stable G t ht) hv 0
    obtain ⟨c,hc⟩ := torus_span red p hv' (rank.central _ hw)
    rw [hc]
    exact W.sum_mem fun i _ => W.smul_mem _ (h.coroot hs (node_root i))
  by_cases hz : d.weightProj a v = 0
  · rw [hz]; exact W.zero_mem
  rcases rank.support a ha _ hz hw with he|he
  · obtain ⟨c,hc⟩ := hp.plus _ he _ hw
    rw [hc]
    exact W.smul_mem _ (h _ he).1
  obtain ⟨c,hc⟩ := hp.minus _ he _ (show F.T.Weight (- -a) (d.weightProj a v)
    by rw [neg_neg]; exact hw)
  rw [hc]
  exact W.smul_mem _ (h _ he).2

theorem line_tangent (red : G.Reductive) (x : Null G) {S : Set (G.Point K)}
    (h : ∀ t, line red x t ∈ S) : x.val ∈ atIdentity S := by
  intro f hf
  have hp : path red x f = 0 := by
    apply Polynomial.funext
    intro t
    rw [path_eval,hf _ (h t),eval_zero]
  rw [← path_linear red x f,hp,coeff_zero]

theorem null_le (red : G.Reductive) : nullSpan G ≤ involutionTangent G := by
  apply Submodule.span_le.mpr
  intro v hv
  exact line_tangent red ⟨v,hv⟩ (fun t => (expPoint red (scale ⟨v,hv⟩ t)).property)

/-- The full-locus case of the tangent-space calculation, including
all non-étale central quotients. -/
theorem whole (red : G.Reductive) : involutionTangent G = nullSpan G := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  exact le_antisymm ((null_roots (rank.rootGroups hd)).contains (null_stable G) red
    (rank.spaces hd)) (null_le red)

end
end PhaseTwo.Span
