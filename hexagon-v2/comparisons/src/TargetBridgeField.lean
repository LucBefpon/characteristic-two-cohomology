import TargetBridgeGenerization
import Char2AtlasGivenSheaf

/-!
The local finite type condition gives just a finite type affine neighborhood
at each point. Choose the generic point from one such open and retain the
original section rings, restriction maps, and germs.
-/
namespace TargetBridge
open TopologicalSpace Char2Atlas
noncomputable section
set_option autoImplicit false

variable {K Y : Type} [Field K] [TopologicalSpace Y] {P : LRS K Y}

structure Neighborhood (P : LRS K Y) (y : Y) where
  dom : Opens Y
  mem : y ∈ dom
  B : Type
  [ring : CommRing B]
  [alg : Algebra K B]
  [finite : Algebra.FiniteType K B]
  chart : Chart P B dom

attribute [instance] Neighborhood.ring Neighborhood.alg Neighborhood.finite

def LocallyFT (P : LRS K Y) : Prop := ∀ y, Nonempty (Neighborhood P y)

def LocallyFT.nb (h : LocallyFT P) (y : Y) : Neighborhood P y := Classical.choice (h y)

structure Generic (P : LRS K Y) where
  η : Y
  point : IsGenericPoint η Set.univ
  field : IsField (P.stalk η)

def LocallyFT.generic [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P) :
    Generic P := by
  let y : Y := Classical.choice (inferInstance : Nonempty Y)
  let D := h.nb y
  letI := D.chart.domain ⟨y, D.mem⟩
  let x := D.chart.spec.symm ⊥
  letI := (D.chart.eval x).toRingHom.toAlgebra
  letI : IsFractionRing D.B (P.stalk x.val) := D.chart.fraction D.chart.generic x.property
  exact ⟨x.val, D.chart.generic, (IsFractionRing.toField D.B).toIsField _⟩

namespace Generic
variable (g : Generic P)

def E := P.stalk g.η
instance : Field g.E := g.field.toField
instance : Algebra K g.E := P.salg _

/-- This uses exactly the stalk at the generic point. -/
abbrev sheaf : GivenSheaf K g.E Y where
  obj := P.obj
  res := P.res
  id := P.id
  comp := P.comp
  glue := P.glue
  gen h := P.germ (generic_mem g.point h)
  compat i h s := P.germ_res i (generic_mem g.point h) s

def toField (y : Y) : P.stalk y →ₐ[K] g.E := P.genMap (g.point.specializes (Set.mem_univ y))

theorem germ_value {U : Opens Y} {y : Y} (hy : y ∈ U) (s : P.obj U) :
    g.toField y (P.germ hy s) = g.sheaf.gen ⟨y,hy⟩ s := P.gen_germ _ _ _

theorem range (y : Y) : (g.toField y).range = g.sheaf.stalks y := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨U, hy, s, rfl⟩ := P.rep y a
    exact ⟨U, hy, s, (g.germ_value hy s).symm⟩
  · rintro ⟨U, hy, s, rfl⟩
    exact ⟨P.germ hy s, g.germ_value hy s⟩

variable [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (h : LocallyFT P)

include h in
theorem inj (y : Y) : Function.Injective (g.toField y) := by
  let D := h.nb y
  let := D.chart.domain ⟨y, D.mem⟩
  exact D.chart.gen_injective (g.point.specializes (Set.mem_univ y)) D.mem

include h in
theorem section_inj (U : Opens Y) : Function.Injective (g.sheaf.toSec U) := by
  intro s t e
  apply P.ext
  intro y hy
  apply g.inj h
  exact (g.germ_value hy s).trans
    ((congrArg (fun a : Sec g.sheaf.stalks U => a.val ⟨y,hy⟩) e).trans
      (g.germ_value hy t).symm)

def sections (U : Opens Y) : P.obj U ≃ₐ[K] Sec g.sheaf.stalks U :=
  AlgEquiv.ofBijective (g.sheaf.toSec U)
    ⟨g.section_inj h U, g.sheaf.surj (g.section_inj h)⟩

def stalkIso (y : Y) : P.stalk y ≃ₐ[K] g.sheaf.stalks y :=
  (AlgEquiv.ofInjective (g.toField y) (g.inj h y)).trans (Subalgebra.equivOfEq _ _ (g.range y))

theorem stalk_val (y : Y) (a : P.stalk y) : (g.stalkIso h y a : g.E) = g.toField y a := rfl

#print axioms LocallyFT.generic
#print axioms sheaf
#print axioms sections
#print axioms stalkIso

end Generic
end
end TargetBridge
