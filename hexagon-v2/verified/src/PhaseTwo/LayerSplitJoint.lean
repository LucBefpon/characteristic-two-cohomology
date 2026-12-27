import PhaseTwo.LayerSplitAligned
import PhaseTwo.IsotypicFiltered

/-! # All three filtrations and every equivariant splitting on their layers -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction GaloisLayer
variable {K E A M N L : Type} [Field K] [Field E] [CharP K 2] [CharP E 2] [Algebra K E]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing M] [Algebra K M]
    [CommRing N] [Algebra K N] {H : AffineGroup K A} (redH : H.Reductive)
    [Field L] [Algebra E L] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} (d : F.Data)
    {V : H.frobeniusTwist.AlgebraAction M} {W : H.frobeniusTwist.AlgebraAction N}
    {D I : ℕ → Submodule K M} {J : ℕ → Submodule K N}
    {R : ℕ → ℤ → Submodule K M} {T : ℕ → ℤ → Submodule K N}
    {f : M →ₗ[K] N} {c n t : ℕ → F.P → ℕ}
    (h : ∀ q m, (R q m).map f = T q m)

def countAt (d : F.Data) (c : ℕ → F.P → ℕ) (q : ℕ) (m : ℤ) (μ : F.P) : ℕ :=
  if d.height μ = m then c q μ else 0

/-- The degree and height cuts belong to the three filtrations. On the height
quotients every rational splitting is compatible with the three orbit decompositions. -/
def Joint (redH : H.Reductive) (d : F.Data)
    (V : H.frobeniusTwist.AlgebraAction M) (W : H.frobeniusTwist.AlgebraAction N)
    (D I : ℕ → Submodule K M) (J : ℕ → Submodule K N)
    (h : ∀ q m, (R q m).map f = T q m) (c n t : ℕ → F.P → ℕ) : Prop :=
  ∃ (a : Layers V.rep R)
    (b : Layers V.rep (fun q m => LinearMap.ker f ⊓ R q m)) (z : Layers W.rep T),
    GaloisLayer.Full a ⊤ D ∧ GaloisLayer.Full b (LinearMap.ker f) I ∧
    GaloisLayer.Full z ⊤ J ∧
    ∀ q m, Nonempty (SplitLayers V.rep W.rep (h q (m-1)) (h q m)) ∧
      ∀ e : SplitLayers V.rep W.rep (h q (m-1)) (h q m),
        Nonempty (Aligned redH d e (a q m) (b q m) (z q m) m
          (countAt d c q m) (countAt d n q m) (countAt d t q m))

variable {M' N' : Type} [CommRing M'] [Algebra E M'] [CommRing N'] [Algebra E N']
    {V' : (H.extendField E).frobeniusTwist.AlgebraAction M'}
    {W' : (H.extendField E).frobeniusTwist.AlgebraAction N'}
    {R' S' : ℕ → ℤ → Submodule E M'} {T' : ℕ → ℤ → Submodule E N'}
    {u : M →+* M'} {v : N →+* N'} {hu : Scalar.Extends K E u} {hv : Scalar.Extends K E v}

theorem joint (hs : Filtered redH d hu V V' ⊤ D R R' c)
    (hk : Filtered redH d hu V V' (LinearMap.ker f) I
      (fun q m => LinearMap.ker f ⊓ R q m) S' n)
    (ht : Filtered redH d hv W W' ⊤ J T T' t)
    (spl : ∀ q m, Nonempty (SplitLayers V.rep W.rep (h q (m-1)) (h q m))) :
    Joint redH d V W D I J h c n t := by
  obtain ⟨_,a,fa,ha⟩ := hs
  obtain ⟨_,b,fb,hb⟩ := hk
  obtain ⟨_,z,fz,hz⟩ := ht
  refine ⟨a,b,z,fa,fb,fz,fun q m => ⟨spl q m,fun e => ?_⟩⟩
  exact ⟨⟨(marked redH e.source (ha q m)).some,(marked redH e.kernel (hb q m)).some,
    (marked redH e.target (hz q m)).some⟩⟩
end
end PhaseTwo.LayerSplit
