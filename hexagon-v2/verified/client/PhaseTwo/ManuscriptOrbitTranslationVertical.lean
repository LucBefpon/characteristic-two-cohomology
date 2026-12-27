import PhaseTwo.ManuscriptOrbitTranslationLocus
import PhaseTwo.ChartVelocity

/-! # The vertical tangent space at the identity -/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}
open _root_.PhaseTwo.Residual CharTwo.Symbol.Jets
variable {U : Y.SubgroupEquations} {I : Ideal R} {v : Y.lie}

def vertical (redY : Y.Reductive) (y : Null Y) (π : Y.Hom G) : Submodule K Y.lie :=
  groupTangent (expPoint redY y).val ⊓ π.tangent.ker

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem step_zero (a : A) (ha : (1 : Y.Point K).eval a = 0) :
    v.val.lin a = 0 ↔ (step v).eval a = 0 := by
  have hh : res K ((step v).eval a) = 0 :=
    (congrArg (fun p : Y.Point K => p.eval a) (step_res v)).trans ha
  have hv : vel K ((step v).eval a) = v.val.lin a := dual_slope v a
  constructor
  · intro h
    exact first_ext (hh.trans (map_zero _).symm) ((hv.trans h).trans (map_zero _).symm)
  intro h
  rw [← hv,h,map_zero]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem step_subgroup : v ∈ tangent U ↔ step v ∈ U.points (Trunc K 2) := by
  rw [U.test]
  have h (a : A) (ha : a ∈ U.ideal) := step_zero (v := v) a
    (show (1 : Y.Point K).eval a = 0 from (U.test _ _).mp (U.points K).one_mem ha)
  exact ⟨fun hv a ha => (h a ha).mp (hv a ha),fun hv a ha => (h a ha).mpr (hv ha)⟩

theorem step_vertical : v ∈ vertical redY y π ↔
    OnClosure redY y (step v) ∧ π.point (step v) = 1 := by
  have hk : v ∈ π.tangent.ker ↔ π.point (step v) = 1 := by
    rw [LinearMap.mem_ker,← (step_injective (G := G)).eq_iff]
    exact by rw [step,step,dual_zero,dual_map]
  rw [vertical,Submodule.mem_inf,hk]
  apply and_congr_left'
  constructor
  · intro hv a ha
    exact (step_zero a (OnClosure.one redY y a ha)).mp
      (hv a ((closure_ideal _ _ _).mp ha))
  intro hv a ha
  have he := (closure_ideal redY y a).mpr ha
  exact (step_zero _ (OnClosure.one redY y a he)).mpr (hv a he)

theorem vertical_coefficient (ht : OnClosure redY y t) (hk : π.point t = 1)
    (hr : reduce I t = 1) (l : Module.Dual K (R ⧸ I^2)) :
    ∃ v ∈ vertical redY y π, ∀ a, v.val.lin a = l (jet I t a) := by
  let v := Dual.ofLin Y (l.comp (jet I t))
  have hv : v ∈ Y.lie := by
    intro a b
    change l (jet I t (a*b)) = Y.ε a * l (jet I t b) + Y.ε b * l (jet I t a)
    rw [jet_derivation hr a b,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine ⟨⟨v,hv⟩,⟨?_,?_⟩,fun _ => rfl⟩
  · intro a ha
    have h := (closure_ideal redY y a).mpr ha
    change l (jet I t a) = 0
    rw [jet_apply,ht a h,OnClosure.one redY y a h,sub_self,map_zero,map_zero]
  apply Subtype.ext
  apply Dual.ext
  intro a
  change l (jet I t (π.pull a)) = 0
  rw [jet_apply,← Hom.point_eval,← Hom.point_eval,hk,map_one,sub_self,map_zero,map_zero]

theorem first_vertical (ht : OnClosure redY y t) (hk : π.point t = 1)
    (hr : reduce I t = 1) (hs : ∀ r ∈ I, r^2 = 0)
    (hl : vertical redY y π ≤ tangent U) :
    ∃ z ∈ U.points R, reduce (I^2) z = reduce (I^2) t := by
  obtain ⟨n,u,f,hu,hf⟩ := coordinates (tangent U)
  let c (i : Fin n) := t.eval (f i) - (1 : Y.Point R).eval (f i)
  have hc (i : Fin n) : c i ∈ I := reduce_one hr _
  obtain ⟨z,hz,_,he⟩ := jet_family hs u hu c hc Finset.univ
  refine ⟨z,hz,Point.ext (AlgHom.ext fun a => ?_)⟩
  symm
  suffices jet I t a = jet I z a from sub_left_inj.mp this
  rw [he]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨v,hv,hval⟩ := vertical_coefficient ht hk hr l
  rw [map_sub,sub_eq_zero,← hval,hf _ (hl hv),map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,mul_comm,hval,jet_apply]

end PhaseTwo.ManuscriptOrbit.Translation
