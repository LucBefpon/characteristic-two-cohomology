import PhaseTwo.ManuscriptSpringerSigns

/-!
# When one attracting subgroup is contained in another
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

def selected (d : F.Data) (η : F.Y) :
    Slice d η {i : d.signedRoots // 0 < Lattice.pair i.val η} where
  j := Subtype.val
  inj := Subtype.val_injective
  pos i := i.property
  surj i hi := ⟨⟨i,hi⟩,rfl⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem rising_le (g : Geometry d) (hr : d.RootRank)
    (h : ∀ b ∈ d.signedRoots, 0 < Lattice.pair b η → 0 < Lattice.pair b θ) :
    F.T.rising η ≤ F.T.rising θ := by
  obtain ⟨e,he,_⟩ := (selected d η).frame g hr
  obtain ⟨c⟩ := e.chart
  intro x hx
  rw [← c.covers x hx]
  refine c.word.positive θ _ (fun i _ _ => ?_)
  rw [he]
  exact h _ i.val.property i.property

theorem parabolic_le (g : Geometry d) (hr : d.RootRank) (ha : a ∈ simpleRoots d.roots) :
    F.T.rising (wallLine d a) ≤ F.T.rising d.twiceRho :=
  rising_le g hr (fun _ h h' => g.support.positive _ (positive_wall g ha h h'))

def ascending (g : Geometry d) : Slice d d.twiceRho (↥d.roots) where
  j i := ⟨i.val,(d.mem_signedRoots _).mpr (.inl i.property)⟩
  inj := fun _ _ h => Subtype.ext (congrArg (fun z : d.signedRoots => z.val) h)
  pos i := g.support.positive _ i.property
  surj i hi := by
    rcases (d.mem_signedRoots _).mp i.property with h|h
    · exact ⟨⟨i.val,h⟩,rfl⟩
    have he : 0 < Lattice.pair (-i.val) d.twiceRho := g.support.positive _ h
    rw [neg_pair] at he
    omega

def descending (g : Geometry d) : Slice d (-d.twiceRho) (↥d.roots) where
  j i := ⟨-i.val,(d.mem_signedRoots _).mpr (.inr (by rw [neg_neg];exact i.property))⟩
  inj := fun _ _ h => Subtype.ext (neg_injective (congrArg (fun z : d.signedRoots => z.val) h))
  pos i := by
    rw [neg_pair,pair_neg',neg_neg]
    exact g.support.positive _ i.property
  surj i hi := by
    rcases (d.mem_signedRoots _).mp i.property with h|h
    · have he : 0 < Lattice.pair i.val d.twiceRho := g.support.positive _ h
      rw [pair_neg'] at hi
      omega
    exact ⟨⟨-i.val,h⟩,Subtype.ext (neg_neg _)⟩

end
end PhaseTwo.ManuscriptSpringer
