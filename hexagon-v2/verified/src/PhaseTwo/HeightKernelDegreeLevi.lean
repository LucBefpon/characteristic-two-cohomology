import PhaseTwo.HeightKernelLabel
import PhaseTwo.HeightKernelDegree
import PhaseTwo.ABDegreeTate

/-! # The induced multiplicity difference for both actual degree-q restriction kernels -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}
open CharTwo.AstraSprint.Levi
open scoped TensorProduct
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redL : L.Reductive) (ι : L.Hom G)
    {E : Type} [Field E] [Algebra K E] [CharP E 2]
open CharTwo.ExtensionA204.OrbitAndOrdinary LeviCheck _root_.PhaseTwo.ABDegree
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
variable [IsAlgClosed K] (red : G.Reductive) (hι : IsLevi ι) (d : F.Data)


/-- Dimension of the μ-weight space in the source degree q after applying
the upper height bound ht μ for the restricted L-action. -/
def sourceCount (q : ℕ) (μ : F.P) : ℕ :=
  multiplicity d ((G.extUntwist red.smooth).alongHom ι).rep (piece G q) μ

def kernelCount (q : ℕ) (μ : F.P) : ℕ := sourceCount ι red d q μ - targetCount d q μ

theorem move_action (g : G.Point K) (x : Untwist K G.FirstExt) :
    move red ((G.extUntwist red.smooth).rep.onPoints g x) =
      (G.tateUntwist red.smooth).rep.onPoints g (move red x) := by
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
  exact (((splitting_spec red).equivariant.untwist red.smooth
    ((G.extAction.frobenius_factor_iff red.smooth).mpr (G.extAction_frobenius red.smooth))
    (G.tate_factors red.smooth)).act g x).symm

omit [Algebra.FiniteType K A] in
theorem tate_source (q : ℕ) (μ : F.P) :
    multiplicity d ((G.tateUntwist red.smooth).alongHom ι).rep (tatePiece red q) μ =
      sourceCount ι red d q μ := by
  symm
  apply multiplicity_image (V := ((G.extUntwist red.smooth).alongHom ι).rep)
    (Z := ((G.tateUntwist red.smooth).alongHom ι).rep) (f := (move red).toLinearMap)
    _ (move red).injective d (piece G q) μ
  intro g x
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,Refine.along_act,Refine.along_act,
    ← AlgebraAction.act_rep,← AlgebraAction.act_rep]
  exact move_action red _ _

theorem tate_target (q : ℕ) (μ : F.P) :
    multiplicity d (L.tateUntwist redL.smooth).rep (tatePiece redL q) μ = targetCount d q μ := by
  have h := multiplicity_image (V := (L.extUntwist redL.smooth).rep)
    (Z := (L.tateUntwist redL.smooth).rep) (f := (move redL).toLinearMap)
    (move_action redL) (move redL).injective d (piece L q) μ
  exact h.symm.trans (target_count redL d q μ)

include hι

theorem ext_degree (q : ℕ) :
    ∃ a : DegreeRestriction redL d ((G.extUntwist red.smooth).alongHom ι).rep
      (L.extUntwist redL.smooth).rep (restriction ι q),
      ∀ μ, multiplicity d a.source (LinearMap.ker (restriction ι q)) μ = kernelCount ι red d q μ ∧
        ∀ J : GoodFiltrationSub d a.source (LinearMap.ker (restriction ι q)), ∀ n : ℕ,
          J.stage n = LinearMap.ker (restriction ι q) →
          factorCount J μ n + targetCount d q μ = sourceCount ι red d q μ := by
  let := finite_piece red q
  obtain ⟨a⟩ := degree_restriction redL (theoremB_degree redL red ι hι d q)
  refine ⟨a,fun μ => ⟨?_,?_⟩⟩
  · rw [kernelCount,sourceCount,a.rank,target_count redL,Nat.add_sub_cancel]
  intro J n hn
  rw [sourceCount,← target_count redL]
  exact a.count μ J n hn

theorem tate_degree (q : ℕ) :
    ∃ a : DegreeRestriction redL d ((G.tateUntwist red.smooth).alongHom ι).rep
      (L.tateUntwist redL.smooth).rep (tateRestriction redL red ι hι q),
      ∀ μ, multiplicity d a.source (LinearMap.ker (tateRestriction redL red ι hι q)) μ =
        kernelCount ι red d q μ ∧
        ∀ J : GoodFiltrationSub d a.source (LinearMap.ker (tateRestriction redL red ι hι q)), ∀ n : ℕ,
          J.stage n = LinearMap.ker (tateRestriction redL red ι hι q) →
          factorCount J μ n + targetCount d q μ = sourceCount ι red d q μ := by
  let := finite_tatePiece red q
  obtain ⟨a⟩ := degree_restriction redL (theoremB_tateDegree redL red ι hι d q)
  refine ⟨a,fun μ => ⟨?_,?_⟩⟩
  · rw [kernelCount,← tate_source,a.rank,tate_target,Nat.add_sub_cancel]
  intro J n hn
  rw [← tate_source,← tate_target redL]
  exact a.count μ J n hn


end
end PhaseTwo.HeightKernel
