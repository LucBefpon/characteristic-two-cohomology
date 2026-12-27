import PhaseTwo.HeightKernelWitness
import PhaseTwo.HeightImageDrop

/-! # Every kernel label satisfies the ambient degree and coroot bounds -/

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
open _root_.PhaseTwo.HeightLevi
variable {P : G.Flag} {e : F.P ≃ₗ[ℤ] P.P} (u : P.Data)


theorem degree_row {q : ℕ} {x : Untwist K G.FirstExt}
    (hx : x ∈ piece G q) (hn : x ≠ 0) :
    ∃ i : u.Λ, u.degree i.val = q ∧ x ∈ u.W (G.extUntwist red.smooth).rep (u.height i.val) := by
  let r := u.extRows red
  obtain ⟨m,hm,hp⟩ := r.exists_height hn
  let y : u.extLevel red m := ⟨x,hm⟩
  obtain ⟨i,hi⟩ := r.readAt_nonzero m y hp
  refine ⟨i,?_,?_⟩
  · have hd := (r.sectionsAt_piece (G.uDegree q) m q (u.extRows_degree red q)
      ((u.extChain red).stepClass m y)).mpr ⟨y,hx,rfl⟩
    exact Classical.byContradiction fun he => hi ((u.mem_sectionPiece _ _ _).mp hd i he)
  rw [r.readAt_height hi]
  exact hm

include redL hι

theorem support {q : ℕ} {μ : F.P} (hm : Matches ι e) (h : 0 < kernelCount ι red d q μ) :
    0 < q ∧ d.Dominant μ ∧ ∃ i : u.Λ, u.degree i.val = q ∧
      d.height μ + ∑ b ∈ outside d u e, |CharTwo.Lattice.pair (e μ) (u.coroot b)| ≤
        u.height i.val ∧
      (¬ Function.Injective ι.pull → u.IndecomposableRoots u.roots →
        d.height μ < u.height i.val) := by
  obtain ⟨hq,hd,x,hx,hn,hw⟩ := kernel_witness redL ι red hι d h
  obtain ⟨i,hi,ht⟩ := degree_row red u hx.1 hn
  let V := (G.extUntwist red.smooth).rep
  let W := ((G.extUntwist red.smooth).alongHom ι).rep
  have hf (g : L.Point K) (y : Untwist K G.FirstExt) :
      W.onPoints g ((LinearMap.id (R := K)) y) = (LinearMap.id (R := K)) (V.onPoints (ι.point g) y) := by
    unfold W V
    rw [LinearMap.id_apply,LinearMap.id_apply,AlgebraAction.act_rep,AlgebraAction.act_rep,
      Refine.along_act]
  have hy : x ∈ (u.W V (u.height i.val)).map LinearMap.id := ⟨x,ht,rfl⟩
  have hb := weight_bound_exact (f := LinearMap.id) hf redL red hι.1 hm d u hy hw hn
  rw [(absolute_eq_iff d μ).mpr hd] at hb
  refine ⟨hq,hd,i,hi,hb,fun hp hir => ?_⟩
  have hj : u.height i.val ≠ 0 := by
    have he := u.degree_le_height i
    omega
  have hh := HeightImage.drop (f := LinearMap.id) hf redL red hι.1 hm d u
    (HeightImage.not_surjective red hp) hir hj hy
  have hh' := (d.split W).height_le ((d.split W).bound hh) hw hn
  change d.height μ ≤ u.height i.val - 1 at hh'
  omega


end
end PhaseTwo.HeightKernel
