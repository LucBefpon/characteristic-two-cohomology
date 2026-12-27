import PhaseTwo.ManuscriptEarlyKoszulSymmetric

/-! # Opposition orbits of degree two -/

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

def Twos (T : CartanSystem n) : Prop :=
  ∀ i, if T.opp i = i then T.fundDegree i = 2 else T.fundDegree i + T.fundDegree (T.opp i) = 2

theorem Twos.value (h : Twos T) (v : Fin n → ℤ) (hv : T.SelfDual v) :
    T.weightDegree v = 2 * ∑ i : T.repSet, v i.val := by
  let f := fun i => v i * T.fundDegree i
  let g := fun i => if i ≤ T.opp i then v i else 0
  have he (i : Fin n) : f i + f (T.opp i) = 2 * (g i + g (T.opp i)) := by
    have hi := h i
    dsimp only [f,g]
    rw [T.opp_involutive,hv i]
    rcases lt_trichotomy (T.opp i) i with h' | h' | h'
    · rw [ite_eq_right h'.ne] at hi
      rw [ite_eq_right (not_le.mpr h'),ite_eq_left h'.le,← mul_add,hi,zero_add,mul_comm]
    · rw [ite_eq_left h'] at hi
      rw [h',hi,ite_eq_left le_rfl]
      ring
    rw [ite_eq_right h'.ne'] at hi
    rw [ite_eq_right (not_le.mpr h'),ite_eq_left h'.le,← mul_add,hi,add_zero,mul_comm]
  have hs : (∑ i, (f i + f (T.opp i))) = ∑ i, 2 * (g i + g (T.opp i)) :=
    Finset.sum_congr rfl fun i _ => he i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Equiv.sum_comp T.opp f,Equiv.sum_comp T.opp g] at hs
  have hg : (∑ i : T.repSet, v i.val) = ∑ i, g i := by
    rw [Finset.univ_eq_attach,Finset.sum_attach _ v,CartanSystem.repSet,Finset.sum_filter]
  rw [hg]
  change ∑ i, f i = _
  omega

theorem Twos.degree (h : Twos T) (red : G.Reductive) (sc : SimplyConnected ht)
    (a : D T.repSet) (ha : 0 ≤ a) :
    (symmetric red sc).deg a = 2*size a := by
  obtain ⟨x,rfl⟩ := (symmetric red sc).surj _ ha
  rw [Coordinates.deg_code,sc.degree_eq_weightDegree red,
    h.value _ ((sc.mem_Λ_iff red x.val).mp x.property.1).1]
  rfl

end
end PhaseTwo.Manuscript.Koszul
