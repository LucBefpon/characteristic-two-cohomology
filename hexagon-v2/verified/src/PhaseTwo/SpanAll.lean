import PhaseTwo.SpanSet

/-! # Theorem C, the two vertex tangent spaces in the Lie algebra -/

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

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {red : G.Reductive} (P : Packet red d x) {v : G.lie}

include P in
theorem AtVertex.characters (hv : AtVertex red x v F)
    (h : Compatible d (orbitSpan x.val) lam) : F.T.dChar lam v = 0 := by
  classical
  let J := d.roots.filter fun a =>
    Supported d (orbitSpan x.val) a ∧ ¬ Even (Lattice.pair lam (d.coroot a))
  let S := J.image (d.component d.roots)
  have hc : CorrectedSet d (expPoint red x).val v lam S := by
    apply CorrectedSet.union_all hv.toral
    intro C hC
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hr,hs,ho⟩ := Finset.mem_filter.mp ha
    let B : Block d (orbitSpan x.val) :=
      ⟨red,orbit_stable x.val,a,hr,fun he => ho (h _ hr he),hs⟩
    exact AtVertex.singleton P (C := B) hv h ho
  obtain ⟨u,t,hu,ht,hs⟩ := hc
  have he : Fourth d (orbitSpan x.val) (lam-u+(lam-u)-t) := by
    intro a ha hm
    have h₁ := hs _ ha
    rw [sub_pair,add_pair,sub_pair]
    by_cases hi : d.component d.roots a ∈ S
    · have hh := h₁.1 hi
      rw [add_pair,add_pair] at hh
      omega
    have hh := h₁.2 hi
    rw [add_pair,add_pair] at hh
    have hk : Even (Lattice.pair lam (d.coroot a)) := by
      by_contra hn
      exact hi (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hm,hn⟩,rfl⟩)
    rw [even_iff_two_dvd] at hk
    omega
  have hh := AtVertex.corrected P hv ht he
  rwa [sub_eq_add_neg,F.T.dChar_add hv.toral,F.T.dChar_neg hv.toral,hu,neg_zero,add_zero] at hh

theorem bound (red : G.Reductive) (x : Null G) : Bound red x := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨P⟩ := packet red d x
  exact P.bound_of_characters fun _ hv _ h => AtVertex.characters P hv h

/-- For every paired orbit closure, the differentials at the identity and zero
are injective and have the same range in the Lie algebra. That range is the
linear span of the Lie closure, with underlying affine subspace its affine span. -/
theorem vertex (red : G.Reductive) (x : Null G) : Vertex red x :=
  vertex_of_bound red x (bound red x)

theorem tangent_equiv (red : G.Reductive) (x : Null G) :
    Nonempty (tangentSpace (groupOne red x) ≃ₗ[K] tangentSpace (lieOrigin red x)) :=
  Vertex.equiv red x (vertex red x)

end
end PhaseTwo.Span
