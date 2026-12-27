import PhaseTwo.LayerChartLevels
import PhaseTwo.LayerChartFull

/-! # The witnesses of the joint filtration theorem display all prescribed multiplicities -/

namespace PhaseTwo.LayerChart
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic LayerSplit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction GaloisLayer
variable {K E A M N L : Type} [Field K] [Field E] [CharP K 2] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing M] [Algebra K M]
    [CommRing N] [Algebra K N] {H : AffineGroup K A} {redH : H.Reductive}
    [Field L] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {V : H.frobeniusTwist.AlgebraAction M} {W : H.frobeniusTwist.AlgebraAction N}
    {D I : ℕ → Submodule K M} {J : ℕ → Submodule K N}
    {R : ℕ → ℤ → Submodule K M} {T : ℕ → ℤ → Submodule K N}
    {f : M →ₗ[K] N} {c n t : ℕ → F.P → ℕ}
    {h : ∀ q m, (R q m).map f = T q m}

/-- The choices quantified by the joint filtration theorem. -/
structure Witness (redH : H.Reductive) (d : F.Data)
    (V : H.frobeniusTwist.AlgebraAction M) (W : H.frobeniusTwist.AlgebraAction N)
    (D I : ℕ → Submodule K M) (J : ℕ → Submodule K N)
    (h : ∀ q m, (R q m).map f = T q m) (c n t : ℕ → F.P → ℕ) where
  src : Layers V.rep R
  ker : Layers V.rep (fun q m => LinearMap.ker f ⊓ R q m)
  tgt : Layers W.rep T
  source : GaloisLayer.Full src ⊤ D
  kernel : GaloisLayer.Full ker (LinearMap.ker f) I
  target : GaloisLayer.Full tgt ⊤ J
  sequence : ∀ q m, Nonempty (SplitLayers V.rep W.rep (h q (m-1)) (h q m)) ∧
      ∀ e : SplitLayers V.rep W.rep (h q (m-1)) (h q m),
        Nonempty (Aligned redH d e (src q m) (ker q m) (tgt q m) m
          (countAt d c q m) (countAt d n q m) (countAt d t q m))

theorem joint_iff : Joint redH d V W D I J h c n t ↔
    Nonempty (Witness redH d V W D I J h c n t) := by
  constructor
  · rintro ⟨a,b,z,ha,hb,hz,e⟩
    exact ⟨⟨a,b,z,ha,hb,hz,e⟩⟩
  rintro ⟨p⟩
  exact ⟨_,_,_,p.source,p.kernel,p.target,p.sequence⟩

namespace Witness
variable (p : Witness redH d V W D I J h c n t)

theorem displays_source : Displays redH d p.src c :=
  fun q m => ⟨_,⟨((p.sequence q m).2 (p.sequence q m).1.some).some.src⟩⟩

theorem displays_kernel : Displays redH d p.ker n :=
  fun q m => ⟨_,⟨((p.sequence q m).2 (p.sequence q m).1.some).some.ker⟩⟩

theorem displays_target : Displays redH d p.tgt t :=
  fun q m => ⟨_,⟨((p.sequence q m).2 (p.sequence q m).1.some).some.tgt⟩⟩

end Witness
end
end PhaseTwo.LayerChart
