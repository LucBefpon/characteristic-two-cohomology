import PhaseTwo.CentralCocycleStage

/-!
# Removing one nonconstant Peter–Weyl row
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def Defect (G : AffineGroup K A) (b : G.Point K → A) (c : G.Point K → G.Point K → K) : Prop :=
  ∀ g h, b (g*h) + algebraMap K A (c h⁻¹ g⁻¹) = b g + G.regularL g (b h)

variable {b : G.Point K → A} {c : G.Point K → G.Point K → K}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Defect.shift (h : Defect G b c) (v : A) :
    Defect G (fun g => b g - (G.regularL g v - v)) c := by
  intro g k
  rw [sub_add_eq_add_sub,h,map_mul,mul_apply_eq_comp,map_sub,map_sub]
  ring

theorem lower (red : G.Reductive) (q : d.SectionData)
    (hs : ∀ n, Function.Surjective (rows q n)) (n : ℕ) (hn : 1 ≤ n)
    (hb : ∀ g, b g ∈ stage q (n+1)) (hr : RegularFamily G b) (hd : Defect G b c) :
    ∃ v : A, ∀ g, b g - (G.regularL g v - v) ∈ stage q n := by
  let B (g : G.Point K) : stage q (n+1) := ⟨_,hb g⟩
  have hB : RegularFamily G B := hr.restrict hb
  have hm (g k : G.Point K) (i : q.labels.Index n) :
      rows q n (B (g*k)) i = rows q n (B g) i +
        TensorProduct.map (inducedAct d.boundedWeights (q.labels.wt n i).1 g) LinearMap.id
          (rows q n (B k) i) := by
    let w : stage q (n+1) := ⟨_,stage_mono q (hn.trans (Nat.le_succ n))
      (stage_scalar q (c k⁻¹ g⁻¹))⟩
    have hw : rows q n w = 0 := (rows_kernel q n w).mpr
      (stage_mono q hn (stage_scalar q _))
    have he : B (g*k) + w = B g + ⟨_,stage_move q (B k).property g⟩ :=
      Subtype.ext (hd g k)
    have he' := congrArg (rows q n) he
    rw [map_add,hw,add_zero,map_add] at he'
    rw [he',Pi.add_apply,rows_move q n (B k) g i]
  have hv (i : q.labels.Index n) :
      ∃ v : BigCell.Factor d.boundedWeights (q.labels.wt n i), ∀ g, rows q n (B g) i =
        TensorProduct.map (inducedAct d.boundedWeights (q.labels.wt n i).1 g) LinearMap.id v - v := by
    let : Module.Finite K (G.Induced d.boundedWeights (q.labels.wt n i).2) :=
      q.finite _
    let p : q.cell.FactorsAt q.labels n →ₗ[K] BigCell.Factor d.boundedWeights
        (q.labels.wt n i) := LinearMap.proj i
    have hreg : RegularFamily G (fun g => rows q n (B g) i) :=
      fun l => hB (l.comp (p.comp (rows q n)))
    exact tensor_split (D := G.Induced d.boundedWeights (q.labels.wt n i).2)
      red (q.label_spec n i).1 (fun g => rows q n (B g) i)
      hreg (fun g k => hm g k i)
  choose v hv' using hv
  obtain ⟨w,hw⟩ := hs n v
  refine ⟨w.val,fun g => ?_⟩
  apply (rows_kernel q n (B g - (⟨_,stage_move q w.property g⟩ - w))).mp
  rw [map_sub,map_sub]
  funext i
  rw [Pi.sub_apply,Pi.sub_apply,Pi.zero_apply,rows_move q n w g i,hw,hv']
  exact sub_self _

end PhaseTwo.CentralCocycle
