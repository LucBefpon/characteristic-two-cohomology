import CharTwo.JointRank
import CharTwo.MinorExistence
import CharTwo.LocalShort
import CharTwo.VertexCartanDimension

/-!
# Joint theorem after constructing sections and root parameters

The torus case uses no ordinary dimension comparison. For nonzero
root systems, the principal minors and rank-one construction eliminate
the two existence inputs for parameters and sections.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
namespace AffineGroup.Flag.Data
open Vertex
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

structure GeometricInputs (d : F.Data) (s : G.Smooth) : Prop where
  reduced : d.NoDouble
  ordinary : d.OrdinaryLower
  residual : F.T.RootBounds s d.D

theorem RootRank.positiveInputs (r : d.RootRank) (red : G.Reductive)
    (hn : d.roots.Nonempty) (h : d.GeometricInputs red.smooth) : d.PositiveInputs red.smooth := by
  let := red.domain
  let z := r.spaces h.reduced
  let q := z.ordinaryOfLower r.central (r.sections h.reduced red) h.ordinary
  exact ⟨h.reduced,fun a ha => ⟨r.choices h.reduced a ha⟩,r.sections h.reduced red,
    h.ordinary,h.residual,q.pairing_of_roots z h.reduced rfl red hn r.central h.residual⟩

theorem RootRank.joint_geometry (r : d.RootRank) (red : G.Reductive)
    (h : d.roots.Nonempty → d.GeometricInputs red.smooth) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  r.joint red (fun hn => r.positiveInputs red hn (h hn))

theorem CorootBasis.joint {I : Type} [Fintype I] (B : d.CorootBasis I)
    (r : d.RootRank) (red : G.Reductive) (hd : d.NoDouble)
    (hr : d.cascade.card = d.r) (lower : d.OrdinaryLower)
    (ih : let := red.domain
          ∀ a, d.DominantRoot a → B.PerpendicularDomain (r.rootGroups hd) a) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  let := red.domain
  exact r.joint_geometry red fun _ =>
    ⟨hd,lower,B.root_bounds (r.spaces hd) r.central red.smooth hr hd ih⟩

end AffineGroup.Flag.Data

theorem joint_of_geometry (choices : RootDataExistence)
    (inputs : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
      [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
      (F : G.Flag) (d : F.Data), d.RootRank ∧ (d.roots.Nonempty → d.GeometricInputs h.smooth)) :
    TheoremA ∧ TheoremB := by
  apply joint_of_rank choices
  intro K _ _ _ A _ _ _ G h F d
  obtain ⟨r,k⟩ := inputs K G h F d
  exact ⟨r,fun hn => r.positiveInputs h hn (k hn)⟩

end
end CharTwo
