import PhaseTwo.GroundFiltrationSumData
import PhaseTwo.GroundFiltrationKernels

/-! # The three graded algebras and the three graded restriction kernels -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField HeightKernel UpperField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]


def extSum (G : AffineGroup K A) : SumData ⊤ G.FirstExtq where
  π := (firstExtNatGrading G).proj
  le _ := le_top
  projects n x _ := extInternal_proj_mem_FirstExtq n x
  fixes n x hx := proj_of_degree hx
  lower n q h x hx := by
    apply LinearMap.mem_ker.mpr
    rw [← proj_of_degree hx,NatGrading.proj_idem,ite_eq_right h.ne']
  full x _ := (firstExtNatGrading G).decompose x

def extKernelSum : SumData (LinearMap.ker ι.pullExt.toLinearMap) (extKernel ι) :=
  (extSum G).subspace (LinearMap.ker ι.pullExt.toLinearMap) (by
    intro q x hx
    have he : ι.pullExt ((firstExtNatGrading G).proj q x) =
        (firstExtNatGrading H).proj q (ι.pullExt x) :=
      ABDegree.pull_projector ι q (Untwist.of K _ x)
    change ι.pullExt x = 0 at hx
    change ι.pullExt ((firstExtNatGrading G).proj q x) = 0
    rw [he,hx,map_zero])

theorem bar_mem (G : AffineGroup K A) (q : ℕ) (x : G.FirstExt) :
    G.barExt.symm x ∈ G.Hq q ↔ x ∈ G.FirstExtq q := by
  rw [← G.barExt_mem_iff,G.barExt.apply_symm_apply]

def barSum (G : AffineGroup K A) : SumData ⊤ G.Hq :=
  (extSum G).transport G.barExt.symm.toLinearEquiv (fun _ => Iff.rfl) (bar_mem G)

theorem bar_mem_ker (x : G.FirstExt) :
    G.barExt.symm x ∈ LinearMap.ker ι.pullH.toLinearMap ↔ x ∈ LinearMap.ker ι.pullExt.toLinearMap := by
  change ι.pullH (G.barExt.symm x) = 0 ↔ ι.pullExt x = 0
  rw [← map_eq_zero_iff H.barExt H.barExt.injective,
    ← ι.pullExt_barExt,G.barExt.apply_symm_apply]

def barKernelSum : SumData (LinearMap.ker ι.pullH.toLinearMap) (barKernel ι) :=
  (extKernelSum ι).transport G.barExt.symm.toLinearEquiv (bar_mem_ker ι)
    (fun q x => and_congr (bar_mem G q x) (bar_mem_ker ι x))

theorem tate_mem (q : ℕ) (x : G.FirstExt) :
    splitting red x ∈ ABReview.tatePiece red q ↔ x ∈ G.FirstExtq q := by
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,h⟩
  exact (splitting red).injective h ▸ hy

def tateSum : SumData ⊤ (ABReview.tatePiece red) :=
  (extSum G).transport (splitting red).toLinearEquiv (fun _ => Iff.rfl) (tate_mem red)

variable (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))

include hι redH in
theorem tate_mem_ker (x : G.FirstExt) :
    splitting red x ∈ LinearMap.ker ι.pullT.toLinearMap ↔ x ∈ LinearMap.ker ι.pullExt.toLinearMap := by
  change ι.pullT (splitting red x) = 0 ↔ ι.pullExt x = 0
  rw [_root_.PhaseTwo.splitting_levi redH red ι hι,map_eq_zero_iff _ (splitting redH).injective]

def tateKernelSum (redH : H.Reductive) (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) :
    SumData (LinearMap.ker ι.pullT.toLinearMap) (tateKernel ι red) :=
  (extKernelSum ι).transport (splitting red).toLinearEquiv (tate_mem_ker redH ι red hι)
    (fun q x => and_congr (tate_mem red q x) (tate_mem_ker redH ι red hι x))

end
end PhaseTwo.GroundFiltration
