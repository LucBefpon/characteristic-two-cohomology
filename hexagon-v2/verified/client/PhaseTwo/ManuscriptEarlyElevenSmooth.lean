import PhaseTwo.ManuscriptEarlyElevenJets

/-! # The root group associated to a parabolic Lie line -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

omit [Algebra.FiniteType K A] in
theorem formal (d : F.Data) (hi : ι.ClosedImmersion) (sm : P.Smooth)
    (hb : F.T.τ.range ≤ (ι.point (R := K)).range)
    {v : G.lie} (hv : v ∈ subgroupLie (ι.point (R := K)).range) (hw : F.T.Weight a v) :
    ∃ f : F.FormalPath (ι.point (R := K)).range a, f.q 1 = v.val.lin := by
  let X (k : ℕ) := {p : ℕ → A →ₗ[K] K //
    SubgroupJet (ι.point (R := K)).range (k+2) p ∧ F.JetWeight a (k+2) p}
  have hs (k : ℕ) (p : X k) : ∃ u : X (k+1), ∀ i, i < k+2 → u.val i = p.val i := by
    obtain ⟨f,hf,hw',he⟩ := liftWeight d hi sm hb (by omega : 0 < k+2) p.property.1 p.property.2
    exact ⟨⟨f,hf,hw'⟩,he⟩
  let s : ∀ k, X k := Nat.rec (motive := X)
    ⟨SubgroupJet.firstSystem v,SubgroupJet.first hv,hw.first⟩
    (fun k u => (hs k u).choose)
  have he (k m i : ℕ) (hm : k ≤ m) (hi : i < k+2) :
      (s m).val i = (s k).val i := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact ((hs m (s m)).choose_spec i (by omega)).trans ih
  let q (i : ℕ) := (s i).val i
  have hq (k i : ℕ) (hi : i < k+2) : q i = (s k).val i := by
    rcases le_total k i with h|h
    · exact he k i i h hi
    · exact (he i k i h (by omega)).symm
  have hj (n : ℕ) : SubgroupJet (ι.point (R := K)).range n q := by
    have hu := (s n).property.1
    refine ⟨fun x => by rw [hq n 0 (by omega),hu.zero],?_,?_,?_⟩
    · intro i hi
      rw [hq n i (by omega),hu.one i (by omega)]
    · intro i hi x y
      rw [hq n i (by omega),hu.mul i (by omega)]
      refine Finset.sum_congr rfl fun u hum => ?_
      have := Finset.mem_antidiagonal.mp hum
      rw [hq n u.1 (by omega),hq n u.2 (by omega)]
    · intro i hi x hx
      rw [hq n i (by omega),hu.vanishes i (by omega) x hx]
  have hw' (n : ℕ) : F.JetWeight a n q := by
    intro i hi t x
    rw [hq n i (by omega),(s n).property.2 i (by omega)]
  exact ⟨⟨q,hj,hw'⟩,hq 0 1 (by decide)⟩

omit [Algebra.FiniteType K A] in
theorem line_subgroup (hs : d.RootSupport) (hd : d.NoDouble)
    (hi : ι.ClosedImmersion) (sm : P.Smooth) (hb : F.T.τ.range ≤ (ι.point (R := K)).range)
    (ha : a ∈ d.signedRoots) (r : F.Parameter a)
    (hv : r.vector ∈ subgroupLie (ι.point (R := K)).range) (x : K) :
    r.u x ∈ (ι.point (R := K)).range := by
  obtain ⟨f,hf⟩ := formal d hi sm hb hv r.vector_weight
  have hn := d.signedRoot_ne ⟨_,ha⟩
  have he := f.scaled d hn
  have hq : (he.parameter hs hd ha).vector = r.vector := by
    apply Subtype.ext
    apply Dual.ext
    intro z
    rw [Parameter.vector_apply,he.parameter_path,f.coeff,hf]
  rw [← (he.parameter hs hd ha).unique r hs hd ha hq]
  exact f.mem d hn hi.image_closed x

end
end PhaseTwo.Manuscript.Parabolic
