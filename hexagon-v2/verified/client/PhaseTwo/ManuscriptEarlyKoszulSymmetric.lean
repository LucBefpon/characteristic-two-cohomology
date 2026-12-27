import PhaseTwo.ManuscriptEarlyKoszulFull
import CharTwo.DegreeTableBridge

/-! # Coordinates on self-dual simply connected weight monoids -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] 
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ} {J : Finset F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit PhaseTwo.ManuscriptLate.Generators
open CharTwo.Extension.OrbitGeometry CharTwo.Extension2C.PoincareOrbits
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {B : Type} [CommRing B] [Algebra K B] {Y : G.AlgebraAction B}
  {H : ℤ → B → Prop} {L : Regular.Grading (algebraMap K B) H}
open AddMonoidAlgebra
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension2C.PoincareAlgebra
open CharTwo.Vertex.Free CharTwo.Extension

variable [CharP K 2]
open CharTwo.DegreeTable
variable {T : CartanSystem n} {ht : HasType d T}

def rep (T : CartanSystem n) (i : Fin n) : T.repSet :=
  ⟨min i (T.opp i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rcases le_total i (T.opp i) with h|h
    · rw [min_eq_left h]
      exact h
    rw [min_eq_right h,T.opp_involutive]
    exact h⟩⟩

theorem rep_opp (T : CartanSystem n) (i : Fin n) : rep T (T.opp i) = rep T i := by
  apply Subtype.ext
  change min (T.opp i) (T.opp (T.opp i)) = min i (T.opp i)
  rw [T.opp_involutive,min_comm]

theorem rep_val (T : CartanSystem n) (i : T.repSet) : rep T i.val = i :=
  Subtype.ext (min_eq_left (Finset.mem_filter.mp i.property).2)

theorem selfDual_rep {v : Fin n → ℤ} (h : T.SelfDual v) (i : Fin n) :
    v (rep T i).val = v i := by
  change v (min i (T.opp i)) = v i
  rcases le_total i (T.opp i) with h'|h'
  · rw [min_eq_left h']
  rw [min_eq_right h',h i]

def symmetric (red : G.Reductive) (sc : SimplyConnected ht) :
    Coordinates d ∅ T.repSet where
  code :=
    { toFun := fun i j => sc.weightEquiv i.val j.val
      map_zero' := by ext;simp
      map_add' := by intro x y;ext;simp }
  inj := by
    intro x y h
    apply Subtype.ext
    apply sc.weightEquiv.injective
    ext i
    rw [← selfDual_rep ((sc.mem_Λ_iff red x.val).mp x.property.1).1 i,
      ← selfDual_rep ((sc.mem_Λ_iff red y.val).mp y.property.1).1 i]
    exact congrFun h (rep T i)
  pos := fun i j => ((sc.mem_Λ_iff red i.val).mp i.property.1).2 j.val
  surj := by
    intro a ha
    let v := fun i => a (rep T i)
    let w := sc.weightEquiv.symm v
    have he : sc.weightEquiv w = v := sc.weightEquiv.apply_symm_apply _
    have hw : w ∈ d.Λ := by
      rw [sc.mem_Λ_iff red,he]
      exact ⟨fun i => congrArg a (rep_opp T i),fun i => ha (rep T i)⟩
    refine ⟨⟨w,hw,by simp⟩,?_⟩
    ext i
    change sc.weightEquiv w i.val = _
    rw [he]
    exact congrArg a (rep_val T i)

end
end PhaseTwo.Manuscript.Koszul
