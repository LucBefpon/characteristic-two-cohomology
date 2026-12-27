import PhaseTwo.GaloisBlockGrade
import PhaseTwo.GroundSequenceBounds
import PhaseTwo.GroundSequenceSchedule
import PhaseTwo.HeightSymbols

/-! # Lifting the orbit summands of an associated graded algebra -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

open GroundFiltration

/-- The filtered algebra and its homogeneous decomposition over the ground field. -/
structure Basis (U : Increasing K R) (X : H.AlgebraAction R) (Y : H.AlgebraAction U.Gr)
    (D : ℕ → Submodule K R) where
  induced : U.Induced X Y
  sum : SumData ⊤ D
  finite : ∀ q, Module.Finite K (D q)
  stable : ∀ q, X.rep.CoeffStable (D q)
  negative : U.space (-1) = ⊥

/-- The system of orbit projections, grouped by both grades of the associated graded. -/
structure Columns (U : Increasing K R) (Y : H.AlgebraAction U.Gr) (D : ℕ → Submodule K R)
    (E I : Type) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E] where
  s : GaloisBlock.System K E U.Gr I
  ht : I → ℤ
  deg : I → ℕ
  rational : ∀ a, Y.rep.Intertwines Y.rep (s.projection a)
  heights : s.Grade U.grade ht
  degrees : s.Grade (fun q => symbols U (D q)) deg

variable (r : Columns U Y D E I)

def Columns.height (a : r.s.Index) := r.ht (r.s.choose a)

def Columns.degree (a : r.s.Index) := r.deg (r.s.choose a)

theorem Columns.read (a : r.s.Index) (u : H.Dual) (z : U.Gr) :
    r.s.projection a (Y.rep.action u z) = Y.rep.action u (r.s.projection a z) :=
  ((Bar.FiniteGroup.intertwines_all _ _ _).mp (r.rational a) u z).symm

theorem Columns.lift (a : r.s.Index) {z : U.Gr} (hz : z ∈ r.s.piece a) :
    ∃ x : U.space (r.height a), x.val ∈ D (r.degree a) ∧ U.term (r.height a) x = z :=
  (symbols_grade _ z).mp ⟨r.degrees.piece_layer a hz,r.heights.piece_layer a hz⟩

theorem Columns.pure (a : r.s.Index) :
    ∃ x : U.space (r.height a), x.val ∈ D (r.degree a) ∧
      U.term (r.height a) x ∈ r.s.piece a ∧ U.term (r.height a) x ≠ 0 := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (r.s.piece_ne a)
  obtain ⟨x,hx,rfl⟩ := r.lift a hz
  exact ⟨x,hx,hz,hn⟩

theorem Columns.detect {q : ℕ} {m : ℤ} {x : U.space m} (hx : x.val ∈ D q)
    {a : r.s.Index} (ha : r.s.projection a (U.term m x) ≠ 0) :
    r.degree a = q ∧ r.height a = m := by
  constructor
  · exact Classical.byContradiction fun he =>
      ha (r.degrees.projection_away a q _ (term_mem x hx) he)
  exact Classical.byContradiction fun he =>
    ha (r.heights.projection_away a m _ ⟨x,rfl⟩ he)

end PhaseTwo.GaloisFiltration
