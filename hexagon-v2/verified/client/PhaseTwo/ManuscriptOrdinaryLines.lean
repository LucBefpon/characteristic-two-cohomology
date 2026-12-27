import PhaseTwo.ManuscriptOrdinaryHighest
import PhaseTwo.RepDStrict

/-!
# Highest weights with multiplicity one for every ordinary orbit normalization

Use the normalization in stationary right invariants. Its evaluation at
the open Borel representative is injective on every highest space.
-/

namespace PhaseTwo.ManuscriptOrdinary
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Integration CharTwo.AstraSprint.TheoremD
open _root_.PhaseTwo.Rep _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 180000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}

def Occurs (X : G.AlgebraAction B) (d : F.Data) (i : F.P) : Prop :=
  ∃ a : B, a ≠ 0 ∧ d.weights.Highest X.rep.onPoints i a

structure Weights (X : G.AlgebraAction B) (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) : Prop where
  support : ∀ i, Occurs X d i ↔ d.Dominant i ∧ ∃ b, i = b - w b
  one : ∀ (i : F.P) (a b : B), d.weights.Highest X.rep.onPoints i a → a ≠ 0 →
    d.weights.Highest X.rep.onPoints i b → ∃! c : K, b = c • a

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem transport {e : B ≃ₐ[K] C} (he : RationalIso X Y e)
    (h : Weights Y d w) : Weights X d w := by
  have hm (i : F.P) (x : B) : d.weights.Highest Y.rep.onPoints i (e x) ↔
      d.weights.Highest X.rep.onPoints i x := by
    apply highest_iff e.toLinearMap e.injective
    intro g a
    rw [X.act_rep,Y.act_rep]
    exact (Equivariant.on_act he.forward g a).symm
  constructor
  · intro i
    rw [← h.support]
    constructor
    · rintro ⟨b,hb,hh⟩
      exact ⟨e b,(map_ne_zero_iff e e.injective).mpr hb,(hm i _).mpr hh⟩
    rintro ⟨c,hc,hh⟩
    obtain ⟨b,rfl⟩ := e.surjective c
    exact ⟨b,(map_ne_zero_iff e e.injective).mp hc,(hm i _).mp hh⟩
  intro i a b ha hn hb
  obtain ⟨c,hc,hu⟩ := h.one _ _ _ ((hm i a).mpr ha) ((map_ne_zero_iff e e.injective).mpr hn)
    ((hm i b).mpr hb)
  refine ⟨c,e.injective (by rw [map_smul,hc]),fun r hr => hu r ?_⟩
  rw [hr,map_smul]

theorem high_normal (red : G.Reductive) (x : Null G) {i : F.P} (a : orbit_normal red x) :
    d.weights.Highest G.regularL i a.val ↔
      d.weights.Highest (orbit_normal_action red x).rep.onPoints i a := by
  apply highest_iff (orbit_normal red x).val.toLinearMap Subtype.val_injective
  intro g y
  rw [(orbit_normal_action red x).act_rep]
  exact stationary_act _ _ _ _ _

theorem at_open (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : OpenAt F (expPoint red x).val) :
    Weights (orbit_normal_action red x) d w := by
  constructor
  · intro i
    rw [← ordinary_lines_open red x hn ho]
    constructor
    · rintro ⟨a,hne,ha⟩
      exact ⟨a.val,a.property,fun h => hne (Subtype.ext h),(high_normal red x a).mpr ha⟩
    rintro ⟨a,ha,hne,hh⟩
    exact ⟨⟨a,ha⟩,fun h => hne (congrArg Subtype.val h),(high_normal red x _).mp hh⟩
  intro i a b ha hn' hb
  have ha' := (high_normal (d := d) red x a).mpr ha
  have hb' := (high_normal (d := d) red x b).mpr hb
  have nz (z : orbit_normal red x) (hh : d.weights.Highest G.regularL i z.val)
      (hne : z ≠ 0) : G.ε z.val ≠ 0 :=
    open_counit red (expPoint red x).property ho ((right_fixed red x _).mp z.property.1)
      hh (fun h => hne (Subtype.ext h))
  let c := G.ε b.val / G.ε a.val
  have hv : b = c • a := by
    apply sub_eq_zero.mp
    by_contra h
    apply nz _ _ h
    · change G.ε (b.val - c • a.val) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (nz a ha' hn'),sub_self]
    change d.weights.Highest G.regularL i (b.val - c • a.val)
    exact ⟨Submodule.sub_mem _ hb'.1 (Submodule.smul_mem _ _ ha'.1),
      fun g hg => by rw [map_sub,map_smul,ha'.2 g hg,hb'.2 g hg]⟩
  exact ⟨c,hv,fun r hr => smul_left_injective K hn' (hr.symm.trans hv)⟩

theorem ordinary_weights (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    Weights (orbit_normal_action red x) d w := by
  obtain ⟨g,hg,v,hv,_⟩ := exists_open_pair red d x
  have hc : OpenCell F (expPoint red x).val (expPoint red (tr x g)).val := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩,hg⟩
  have he := open_cell_unique red d hn hv ho hc
  subst v
  exact transport ((model_motion red x g).rational red.smooth) (at_open red d (tr x g) hv hg)

end
end PhaseTwo.ManuscriptOrdinary
