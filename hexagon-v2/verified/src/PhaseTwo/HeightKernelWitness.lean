import PhaseTwo.HeightKernelDegreeKernel
import CharTwo.TorusSymbol

/-! # Positive degree and highest vectors detecting nonzero kernel multiplicities -/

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


omit [IsAlgClosed K] in
theorem degree_zero_scalar {x : G.H} (hx : x ∈ G.Hq 0) :
    ∃ c : K, x = algebraMap K G.H c := by
  obtain ⟨z,hz,rfl⟩ := Bar.mem_degree.mp hx
  let c := z.val []
  have he : z = c • (1 : Bar.cycles K G.Aug) := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    change z.val l = c * Bar.Raw.unit l
    cases l with
    | nil => exact (mul_one c).symm
    | cons x xs =>
      rw [Bar.mem_piece.mp hz _ (by simp)]
      exact (mul_zero c).symm
  refine ⟨c,?_⟩
  rw [he,map_smul,map_one,Algebra.algebraMap_eq_smul_one]

omit [IsAlgClosed K] in
theorem degree_zero_kernel {x : G.FirstExt} (hx : x ∈ G.FirstExtq 0)
    (hf : ι.pullExt x = 0) : x = 0 := by
  have hy : G.barExt.symm x ∈ G.Hq 0 := by
    rw [← G.barExt_mem_iff,AlgEquiv.apply_symm_apply]
    exact hx
  obtain ⟨c,hc⟩ := degree_zero_scalar hy
  have he : ι.pullH (G.barExt.symm x) = 0 := by
    apply L.barExt.injective
    rw [← ι.pullExt_barExt,AlgEquiv.apply_symm_apply,hf,map_zero]
  rw [hc,AlgHom.commutes] at he
  let : Nontrivial L.H := Bar.nontrivial_cup K L.Aug
  have h0 : c = 0 := (algebraMap K L.H).injective (he.trans (map_zero _).symm)
  apply G.barExt.symm.injective
  rw [hc,h0,map_zero,map_zero]

include redL hι in
theorem kernel_witness {q : ℕ} {μ : F.P} (h : 0 < kernelCount ι red d q μ) :
    0 < q ∧ d.Dominant μ ∧
      ∃ x ∈ extDegreeKernel ι q, x ≠ 0 ∧
        x ∈ d.weight ((G.extUntwist red.smooth).alongHom ι).rep μ := by
  classical
  obtain ⟨J,_,_,n,hn⟩ := ext_kernel_finiteGood redL ι red hι d q
  rw [← ext_kernel_count redL ι red hι d q μ] at h
  have hp : 0 < factorCount J μ n := by rw [count_factors redL J μ hn]; exact h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨_,_,⟨s⟩⟩ := Finset.mem_filter.mp hi
  let X := ((G.extUntwist red.smooth).alongHom ι).rep
  have ht : topWeight d X (extDegreeKernel ι q) μ ≠ ⊥ := by
    intro he
    change 0 < Module.finrank K (topWeight d X (extDegreeKernel ι q) μ) at h
    rw [he] at h
    simp at h
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp ht
  refine ⟨Nat.pos_of_ne_zero ?_,s.dominant,x,hx.1.1,hx0,hx.2⟩
  intro hq
  subst q
  exact hx0 (show x.val = 0 from degree_zero_kernel ι hx.1.1.1 hx.1.1.2)


end
end PhaseTwo.HeightKernel
