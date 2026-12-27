import PhaseTwo.RepRootRepresentative
import PhaseTwo.RepLieChart

/-!
# A global polynomial slice at a single dominant root in characteristic two
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

local notation "Tₐ" => p.operatorAt g.root

variable (e : RootEnds g h)


def rootEquation (w : RootSource g h e) : RootSource g h e →ₗ[K] G.lie :=
  ((correctedEq g h (1 + e.bot w.2) (e.top w.2) w.1.val).comp
    (rootVariable (αr)).subtype).coprod
      (((LinearMap.toSpanSingleton K G.lie Fₐ).comp e.bot) +
        ((LinearMap.toSpanSingleton K G.lie Eₐ).comp e.top))

theorem rootEquation_apply (w t : RootSource g h e) :
    rootEquation g h e w t = correctedEq g h (1 + e.bot w.2) (e.top w.2) w.1.val t.1.val +
      (e.bot t.2 • Fₐ + e.top t.2 • Eₐ) := rfl

def rootLift (w : RootSource g h e) : G.lie :=
  correctedRoot g h (1 + e.bot w.2) (e.top w.2) w.1.val

theorem rootLift_zero : rootLift g h e 0 = Fₐ := by
  change correctedRoot g h (1 + e.bot 0) (e.top 0) 0 = Fₐ
  rw [map_zero,map_zero,add_zero,corrected_origin]

theorem rootEquation_zero : rootEquation g h e 0 = rootRep g h e := by
  apply LinearMap.ext
  intro t
  rw [rootEquation_apply,rootRep_apply]
  change correctedEq g h (1 + e.bot 0) (e.top 0) 0 t.1.val + _ = _
  rw [map_zero,map_zero,add_zero,correctedEq_origin]

theorem rootLift_deriv {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {z : (R →ₐ[K] K) → RootSource g h e} {dz : ι → RootSource g h e}
    (hz : DAt v z dz) (hx : z x = 0) :
    DAt v (fun t => rootLift g h e (z t)) (fun i => rootRep g h e (dz i)) := by
  have hu := (hz.lin (LinearMap.fst K _ _)).lin (rootVariable (αr)).subtype
  have hw := hz.lin (LinearMap.snd K _ _)
  have hc := (DAt.const v (1 : K)).add (hw.lin e.bot)
  have hb := hw.lin e.top
  have hd := hu.rootLift g h hc hb (by rw [hx,map_zero,map_zero])
    (by rw [hx,map_zero,map_zero,add_zero]) (by rw [hx,map_zero,map_zero])
  refine hd.congr (fun _ => rfl) (fun i => ?_)
  rw [rootRep_apply,zero_add]
  change e.bot (dz i).2 • Fₐ + Sh (dz i).1.val + e.top (dz i).2 • Eₐ = _
  abel

theorem rootEquation_reg {z : (R →ₐ[K] K) → RootSource g h e} (hz : Reg z)
    (w : RootSource g h e) : Reg (fun t => rootEquation g h e (z t) w) := by
  have hu := (hz.lin (LinearMap.fst K _ _)).lin (rootVariable (αr)).subtype
  have hw := hz.lin (LinearMap.snd K _ _)
  have hc := (Reg.const (1 : K)).add (hw.lin e.bot)
  have hb := hw.lin e.top
  exact (hu.rootEq g h hc hb w.1.val).add (Reg.const (e.bot w.2 • Fₐ + e.top w.2 • Eₐ))

def rootSlice : LieSlice (p.vectors_square g.root) (RootSource g h e) where
  sq w := (rootResidualSq g h ht red w.1,0)
  lift := rootLift g h e
  equation := rootEquation g h e
  rep := rootRep g h e
  lift_zero := rootLift_zero g h e
  eq_zero := rootEquation_zero g h e
  square w := by
    rw [rootEquation_apply]
    change G.rsq (rootLift g h e w) = _ + (e.bot 0 • Fₐ + e.top 0 • Eₐ)
    rw [map_zero,map_zero,zero_smul,zero_smul,zero_add,add_zero]
    exact corrected_square g h ht red _ _ w.1.property.1 (e.kills _)
  ker := rootRep_ker g h e
  disj := rootRep_disjoint g h e
  gen := rootRep_gen g h e
  deriv := rootLift_deriv g h e
  reg := rootEquation_reg g h e


end PhaseTwo.Rep
