import PhaseTwo.HeightConjugatePositive
import PhaseTwo.HeightConjugateReflection

/-! # Exact extension of the based root datum and both grading cocharacters -/

noncomputable section
namespace PhaseTwo.HeightConjugate
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r : ℕ} {T : G.Torus r} {F : G.Flag} {d : F.Data}
    {L : Type} [Field L] [Algebra K L]

variable (L) [CharP K 2] [IsAlgClosed K] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A] (red : G.Reductive) (d : F.Data)

theorem extended_positive (a : F.P) :
    a ∈ d.roots ↔ (extendedFlag L red d).PositiveRoot a := by
  obtain ⟨e⟩ := (extendedFlag L red d).data_exists (red.extendField L)
  rw [← roots_eq L red d e]
  exact e.positive a

theorem extended_reflection (a : F.P) (ha : a ∈ d.roots) :
    (extendedFlag L red d).Coroot a (d.coroot a) :=
  ⟨(d.reflection a ha).1,reflected_hom (d.reflection a ha)⟩

theorem extended_longest : (extendedFlag L red d).Longest d.w₀ := by
  obtain ⟨e⟩ := (extendedFlag L red d).data_exists (red.extendField L)
  let b : (extendedFlag L red d).Data :=
    ⟨d.roots,extended_positive L red d,d.coroot,extended_reflection L red d,
      e.w₀,e.longest,d.cascade,d.recursion⟩
  have hw : b.w₀ = d.w₀ := by
    apply LinearEquiv.ext
    intro a
    exact sub_right_inj.mp
      (((b.index_geometry (red.extendField L)).2 a).trans ((d.index_geometry red).2 a).symm)
  rw [← hw]
  exact b.longest

/-- In the transported coordinates all the integral data, including the
longest element, agree definitionally. -/
def extendedData : (extendedFlag L red d).Data :=
  ⟨d.roots,extended_positive L red d,d.coroot,extended_reflection L red d,
    d.w₀,extended_longest L red d,d.cascade,d.recursion⟩

theorem extended_cocharacter (a : F.Y) (t : Kˣ) :
    (extendedFlag L red d).T.τ (cocharacter a (extendUnits L t)) =
      extendPoint L (F.T.τ (cocharacter a t)) := by
  exact (congrArg (scalar_torus L F.T).τ (extend_cocharacter L a t).symm).trans
    (extend_chart L F.T (cocharacter a t))

end PhaseTwo.HeightConjugate
end
