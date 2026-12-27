import PhaseTwo.ManuscriptOrbitSmoothTransfer

/-!
# Reduction to orthogonal roots by a dimension bound

The cascade has exactly r members. If the tangent space supplies a
direction for every signed root, equality with the variety dimension
forces the cascade to contain every positive root. The same situation
holds under either divisibility hypothesis at the vertex.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity

open CharTwo.Extension.FaceData

def Orthogonal (d : F.Data) : Prop := ∀ a ∈ d.signedRoots, ∀ b ∈ d.roots,
    a ≠ b → a ≠ -b → Lattice.pair a (d.coroot b) = 0

theorem dimension_bound (red : G.Reductive) (d : F.Data) :
    d.D ≤ d.signedRoots.card ∧ (d.D = d.signedRoots.card ↔ Orthogonal d) := by
  obtain ⟨h,_,e,⟨r⟩⟩ := reductive_root_hypotheses d red
  have hr := e.rank r.involutive
  have hc : d.cascade.card ≤ d.N := Finset.card_le_card d.recursion.subset
  rw [signedRoots_card_eq_two_mul_N h.signed,Data.D]
  refine ⟨by omega,?_,?_⟩
  · intro hd
    have he : d.cascade = d.roots := Finset.eq_of_subset_of_card_le d.recursion.subset
      (show d.N ≤ _ by omega)
    intro a ha b hb hne hn
    rw [← he] at hb
    rcases (d.mem_signedRoots _).mp ha with ha' | ha'
    · rw [← he] at ha'
      exact e.orthogonal r.involutive ha' hb hne
    rw [← he] at ha'
    have hz := e.orthogonal r.involutive ha' hb (fun h => hn (neg_eq_iff_eq_neg.mp h))
    rwa [neg_pair,neg_eq_zero] at hz
  intro ho
  have he : d.roots ⊆ d.cascade := by
    intro a ha
    by_contra hn
    have hx := e a
    rw [Finset.sum_eq_zero,sub_eq_zero] at hx
    · have ht := ((d.longest_iff_signs red _).mp d.longest).2 _ ha
      rw [← hx] at ht
      exact h.signed.asymmetric ha ht
    intro b hb
    have hneg : a ≠ -b := by
      rintro rfl
      exact h.signed.asymmetric (d.recursion.subset hb) ha
    rw [ho a ((d.mem_signedRoots _).mpr (.inl ha)) b (d.recursion.subset hb)
      (fun he => hn (he.symm ▸ hb)) hneg,zero_smul]
  have hx : d.N ≤ d.cascade.card := Finset.card_le_card he
  omega

theorem orthogonal_of_even (red : G.Reductive)
    (he : ∀ a ∈ d.roots, ∀ b ∈ d.roots, Even (Lattice.pair a (d.coroot b))) :
    Orthogonal d := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have h (a) (ha : a ∈ d.roots) (b) (hb : b ∈ d.roots)
      (hne : a ≠ b) (hn : a ≠ -b) : Lattice.pair a (d.coroot b) = 0 := by
    have hh := pair_eq_zero_of_even_pairings rank.support.signed hd (positive_signed ha)
      (positive_signed hb) hne hn
    rw [signedCoroot_of_mem_roots d ha,signedCoroot_of_mem_roots d hb] at hh
    exact (hh (he _ ha _ hb) (he _ hb _ ha)).1
  intro a ha b hb hne hn
  rcases (d.mem_signedRoots _).mp ha with ha' | ha'
  · exact h a ha' b hb hne hn
  have hh := h _ ha' b hb (fun h => hn (neg_eq_iff_eq_neg.mp h)) (fun h => hne (neg_injective h))
  rwa [neg_pair,neg_eq_zero] at hh

theorem RootsEven.orthogonal (h : RootsEven d) (red : G.Reductive) : Orthogonal d := by
  apply orthogonal_of_even red
  intro a ha b _
  obtain ⟨x,rfl⟩ := h a ha
  rw [smul_pair,two_mul]
  exact Even.add_self _

theorem CorootsEven.orthogonal (h : CorootsEven d) (red : G.Reductive) : Orthogonal d := by
  apply orthogonal_of_even red
  intro a _ b hb
  obtain ⟨x,hx⟩ := h b hb
  rw [hx,pair_smul (F := F),two_mul]
  exact Even.add_self _

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Orthogonal.pair_zero (h : Orthogonal d) {a b : F.P}
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.roots) :
    (Lattice.pair a (d.coroot b) : K) = 0 := by
  by_cases he : a = b
  · rw [he,(d.reflection _ hb).1,Int.cast_ofNat,CharTwo.two_eq_zero]
  by_cases hn : a = -b
  · rw [hn,neg_pair,(d.reflection _ hb).1,Int.cast_neg,Int.cast_ofNat,CharTwo.two_eq_zero,neg_zero]
  rw [h _ ha _ hb he hn,Int.cast_zero]

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem Orthogonal.no_sum (h : Orthogonal d) {a b : F.P}
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots) : a + b ∉ d.signedRoots := by
  have hp (c : F.P) (hc : c ∈ d.roots) (x : F.P) (hx : x ∈ d.signedRoots)
      (hn : x ≠ c) : Lattice.pair x (d.coroot c) ≤ 0 := by
    by_cases he : x = -c
    · rw [he,neg_pair,(d.reflection _ hc).1]
      decide
    rw [h _ hx _ hc hn he]
  have hu (x y : F.P) (hx : x ∈ d.signedRoots) (hy : y ∈ d.signedRoots)
      (hc : x+y ∈ d.roots) : False := by
    have hx' := hp _ hc _ hx (fun he => d.signedRoot_ne ⟨y,hy⟩ (left_eq_add.mp he))
    have hy' := hp _ hc _ hy (fun he => d.signedRoot_ne ⟨x,hx⟩ (right_eq_add.mp he))
    have he := (d.reflection _ hc).1
    rw [add_pair] at he
    omega
  intro hs
  rcases (d.mem_signedRoots _).mp hs with h' | h'
  · exact hu _ _ ha hb h'
  rw [neg_add] at h'
  exact hu _ _ ((d.mem_signedRoots _).mpr (by rw [neg_neg,or_comm]; exact (d.mem_signedRoots _).mp ha))
    ((d.mem_signedRoots _).mpr (by rw [neg_neg,or_comm]; exact (d.mem_signedRoots _).mp hb)) h'

end PhaseTwo.ManuscriptOrbit.Smooth
