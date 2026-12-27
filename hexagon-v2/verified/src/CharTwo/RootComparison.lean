import CharTwo.MiddleOrdinary
import CharTwo.LocalInduction

/-!
# Joint comparison after the ordinary dimension calculation

The only external inputs here are structural root geometry and the
residual bounds. In a family with simple coroot bases the bounds
follow by induction from the existence of the smaller subgroup maps.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A]

namespace AffineGroup.Flag.Data
variable {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem RootRank.comparison (rank : d.RootRank) (red : G.Reductive) (hr : d.NoDouble)
    (hb : F.T.RootBounds red.smooth d.D) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  rank.joint_geometry red fun _ => ⟨hr,rank.ordinary_lower red hr,hb⟩

def RootRank.ordinary (rank : d.RootRank) (red : G.Reductive) (hr : d.NoDouble) :
    d.OrdinaryData :=
  (rank.sectionData hr red).toOrdinaryData (rank.ordinary_lower red hr)

theorem RootRank.ordinary_spaces (rank : d.RootRank) (red : G.Reductive) (hr : d.NoDouble) :
    (rank.ordinary red hr).parameters.RootSpaces := by
  let := red.domain
  exact rank.spaces hr

end AffineGroup.Flag.Data

namespace Local.Stage
attribute [local instance] ring algebra finite indices

theorem family {L : Set (Stage K)}
    (lower : ∀ S ∈ L, ∀ a, S.d.DominantRoot a → ∃ T ∈ L, Nonempty (S.Step T a)) :
    Family L :=
  ⟨fun S _ _ => S.rank.ordinary_lower S.red S.reduced,lower⟩

theorem comparison {L : Set (Stage K)}
    (lower : ∀ S ∈ L, ∀ a, S.d.DominantRoot a → ∃ T ∈ L, Nonempty (S.Step T a))
    {S : Stage K} (hs : S ∈ L) : S.G.TheoremAAt S.red.smooth ∧ S.d.TheoremBAt S.red.smooth :=
  (family lower).joint hs

end Local.Stage

theorem joint_of_roots (choices : RootDataExistence)
    (inputs : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
      [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
      (F : G.Flag) (d : F.Data),
      d.RootRank ∧ d.NoDouble ∧ F.T.RootBounds h.smooth d.D) :
    TheoremA ∧ TheoremB := by
  apply joint_of_geometry choices
  intro K _ _ _ A _ _ _ G h F d
  obtain ⟨r,k,b⟩ := inputs K G h F d
  exact ⟨r,fun _ => ⟨k,r.ordinary_lower h k,b⟩⟩

end
end CharTwo
