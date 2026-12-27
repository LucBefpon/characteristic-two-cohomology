import PhaseTwo.ManuscriptOrbitBorelFactor
import PhaseTwo.RepStationaryJet

/-!
# The second-order obstruction detects the reduced stabilizer

If the obstruction is zero modulo the differential image, the second
coefficient on the stabilizer ideal agrees with an ordinary derivation.
It therefore kills every square in that ideal. Every function vanishing
on the reduced stabilizer has such a square, which proves the tangent
criterion without choosing coordinates on the finite quotient.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Local.Jet CharTwo.Symbol.Jets
open CharTwo.Extension.Splitting
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {g h : G.Point (CoeffRing K)} {v w : G.lie}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem commutator_compare (hi : n^2 = 1)
    (he : term G 2 (commJet g n).eval.toLinearMap =
          term G 1 (commJet h n).eval.toLinearMap) :
    term G 2 (g * base _ n * g⁻¹).eval.toLinearMap =
      term G 1 (h * base _ n * h⁻¹).eval.toLinearMap := by
  let N := base (CoeffRing K) n
  have h₁ : term G 1 N.eval.toLinearMap = 0 := by
    apply Dual.ext
    intro a
    change CharTwo.Local.Jet.component 1 (algebraMap K (CoeffRing K) (n.eval a)) = 0
    rw [component_scalar,ite_eq_right (by decide)]
  have h₂ : term G 2 N.eval.toLinearMap = 0 := by
    apply Dual.ext
    intro a
    change CharTwo.Local.Jet.component 2 (algebraMap K (CoeffRing K) (n.eval a)) = 0
    rw [component_scalar,ite_eq_right (by decide)]
  have he' (q : G.Point (CoeffRing K)) : q * base _ n * q⁻¹ = commJet q n * N := by
    rw [commJet,mul_assoc _ _ N,show N = base (CoeffRing K) n from rfl,
      ← base_mul,← sq,hi,base_one,mul_one]
  rw [he' g,he' h,Point.mul_lin,Point.mul_lin,conv_second,conv_first,h₁,h₂,
    mul_zero,mul_zero,mul_zero,zero_add,zero_add,zero_add,he]

omit [IsAlgClosed K] in
theorem second_on_ideal (s : G.Smooth) (hi : n^2 = 1)
    (hg : term G 0 g.eval.toLinearMap = 1)
    (hv : term G 1 g.eval.toLinearMap = v.val) (hk : diffOp n v = 0)
    (hw : term G 1 h.eval.toLinearMap = w.val)
    (he : term G 2 (commJet g n).eval.toLinearMap =
          term G 1 (commJet h n).eval.toLinearMap)
    {a : A} (ha : a ∈ ((G.involutionAction s).schemeStabilizer (involutionEval n hi)).ideal) :
    CharTwo.Local.Jet.component 2 (g.eval a) = w.val.lin a := by
  let Y := G.involutionAction s
  let y := involutionEval n hi
  let D := Y.schemeStabilizer y
  have ht : v ∈ tangent D := by
    rw [show D = _ from rfl,tangent_stabilizer,show Y = _ from rfl,show y = _ from rfl,
      involutionDifferential_ker]
    exact hk
  change a ∈ Submodule.span A (Set.range fun b => Y.orbitAt y b - algebraMap K A (y b)) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    obtain ⟨c,rfl⟩ := Inversion.restrict_surjective G.σ b
    have hh : w.val.lin (Y.orbitAt y (Inversion.restrict G.σ c)) =
        CharTwo.Local.Jet.component 1 ((h * base _ n * h⁻¹).eval c) := by
      rw [← hw,term_apply,← involution_orbit_test n hi s h]
      rfl
    have hg' : CharTwo.Local.Jet.component 2 (g.eval (Y.orbitAt y (Inversion.restrict G.σ c))) =
        CharTwo.Local.Jet.component 2 ((g * base _ n * g⁻¹).eval c) := by
      rw [← involution_orbit_test n hi s g]
      rfl
    rw [map_sub,map_sub,map_sub,AlgHom.commutes,component_scalar,ite_eq_right (by decide),
      show w.val.lin (algebraMap K A _) = 0 from LinearMap.congr_fun (G.jetCovector_scalar _) w,
      sub_zero,sub_zero,hg',hh]
    exact congrArg (fun z : G.Dual => z.lin c) (commutator_compare hi he)
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul r a ha ih =>
    have ha₀ : CharTwo.Local.Jet.component 0 (g.eval a) = 0 :=
      (congrArg (fun z : G.Dual => z.lin a) hg).trans (D.counit a ha)
    have ha₁ : CharTwo.Local.Jet.component 1 (g.eval a) = 0 :=
      (congrArg (fun z : G.Dual => z.lin a) hv).trans (ht a ha)
    have hr : CharTwo.Local.Jet.component 0 (g.eval r) = G.ε r := congrArg (fun z : G.Dual => z.lin r) hg
    rw [smul_eq_mul,map_mul,component_mul_two,ha₀,ha₁,hr,ih,mul_zero,mul_zero,zero_add,
      add_zero,w.property r a,D.counit a ha,zero_mul,add_zero]

omit [IsAlgClosed K] in
theorem central_stabilizer (s : G.Smooth) (hi : n^2 = 1) :
    (G.involutionAction s).stabilizer (involutionEval n hi) = central n := by
  ext g
  rw [mem_involution_stabilizer_iff,Subgroup.mem_centralizer_singleton_iff,
    Commute,SemiconjBy,mul_inv_eq_iff_eq_mul]

theorem obs_zero_mem (red : G.Reductive) (hi : n^2 = 1) (v : (diffOp n).ker)
    (hv : obsMap red.smooth hi v = 0) : v.val ∈ subgroupLie (central n) := by
  obtain ⟨g,hg,hg'⟩ := tangent_jet G red.smooth v.val
  rw [obsMap_eq_of_lift red.smooth hi hg hg',Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨w,hw⟩ := hv
  obtain ⟨h,hh,hh'⟩ := tangent_jet G red.smooth w
  have he : term G 2 (commJet g n).eval.toLinearMap =
      term G 1 (commJet h n).eval.toLinearMap := by
    rw [commJet_term1 hi hh hh',hw]
    rfl
  let y := involutionEval n hi
  let Y := G.involutionAction red.smooth
  have hf : Full Y y := by
    let x := psiPoint red ⟨n,hi⟩
    have he' : atE red x = y := congrArg G.involutionPoints.symm (expPoint_psiPoint red _)
    rw [← he']
    exact group_full red x (cone_full red x)
  have hs := OrbitFieldChain.height_one (OrbitFieldChain.observed_group red y) hf
  rw [← central_stabilizer red.smooth hi]
  intro a ha
  have ha' : a ∈ (Y.schemeStabilizer y).ideal.radical := by
    rw [Y.stabilizer_radical]
    exact ha
  have h₂ := second_on_ideal red.smooth hi hg hg' v.property hh' he (hs a ha')
  have hε := ((Y.schemeStabilizer y).counit (a^2) (hs a ha'))
  rw [map_pow,sq] at hε
  have h₀ := mul_self_eq_zero.mp hε
  rw [sq,w.property,h₀,zero_mul,add_zero,← sq,map_pow,sq,component_mul_two,
    add_left_comm,mul_comm (CharTwo.Local.Jet.component 0 _),CharTwo.add_self_eq_zero,add_zero] at h₂
  rw [← hg']
  exact mul_self_eq_zero.mp h₂

theorem obs_zero_iff (red : G.Reductive) (hi : n^2 = 1) (v : (diffOp n).ker) :
    obsMap red.smooth hi v = 0 ↔ v.val ∈ subgroupLie (central n) := by
  refine ⟨obs_zero_mem red hi v,fun hv => ?_⟩
  let H := central n
  let D := (G.involutionAction red.smooth).schemeStabilizer (involutionEval n hi)
  obtain ⟨u,hu⟩ := (Hull.tangent H).symm.le hv
  obtain ⟨j,hj₀,hj₁⟩ := tangent_jet _ (Hull.smooth H (centralizer_connected red hi)) u
  let g := (Hull.incl H).point j
  have hg₀ : term G 0 g.eval.toLinearMap = 1 := by
    apply Dual.ext
    intro a
    exact congrArg (fun z : (Hull.scheme H).Dual => z.lin (Hull.π H a)) hj₀
  have hg₁ : term G 1 g.eval.toLinearMap = v.val.val := by
    rw [← hu]
    apply Dual.ext
    intro a
    exact congrArg (fun z : (Hull.scheme H).Dual => z.lin (Hull.π H a)) hj₁
  have hd : D.ideal ≤ (closed H).ideal := by
    have he : D.ideal.radical = (closed H).ideal := by
      rw [show D = _ from rfl,stabilizer_radical,central_stabilizer]
      rfl
    exact Ideal.le_radical.trans he.le
  have hc := (involution_stabilizer_test n hi red.smooth g).mp (points_le hd ⟨j,rfl⟩)
  have he : commJet g n = 1 := by rw [commJet,hc,← base_mul,← sq,hi,base_one]
  rw [obsMap_eq_of_lift red.smooth hi hg₀ hg₁]
  suffices h : obsLift hi hg₀ hg₁ v.property = 0 by rw [h]; rfl
  apply Subtype.ext
  change term G 2 (commJet g n).eval.toLinearMap = 0
  rw [he]
  apply Dual.ext
  intro a
  change CharTwo.Local.Jet.component 2 (algebraMap K (CoeffRing K) (G.ε a)) = 0
  rw [component_scalar,ite_eq_right (by decide)]

end PhaseTwo.ManuscriptOrbit
