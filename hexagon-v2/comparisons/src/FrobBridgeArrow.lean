import FrobBridgeModules

/-! The absolute Frobenius arrow and the diagram of module sheaves for
extension along a morphism of locally ringed spaces. -/
namespace FrobBridge.Space
open CategoryTheory TopologicalSpace Char2Atlas CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false

variable {X Y Z : Space}

/-- The domain uses the direct image functor applied to the structure module. -/
abbrev FromFrob (X : Space) :=
  (push X.absolute).obj X.structureModule ⟶ X.structureModule

theorem twist (U : Opens X.pts) (r : X.obj U)
    (s : ((push X.absolute).obj X.structureModule).obj U) :
    r • s = r ^ 2 * (show X.obj U from s) := rfl

def sectionsOf (σ : X.FromFrob) (U : Opens X.pts) : X.obj U →+ X.obj U :=
  (σ.app U).toAddMonoidHom

theorem sectionsOf_linear (σ : X.FromFrob) (U : Opens X.pts) : FLinear 1 (sectionsOf σ U) :=
  fun r s => (σ.app U).map_smul r s

def ofSections (X : Space) (a : ∀ U, X.obj U →+ X.obj U)
    (h : ∀ {U V} (i : V ≤ U) (s : X.obj U), X.res i (a U s) = a V (X.res i s))
    (l : ∀ U, FLinear 1 (a U)) : X.FromFrob where
  app U := { toAddHom := (a U).toAddHom, map_smul' := fun r s => l U r s }
  natural i s := h i s

theorem retract_iff (σ : X.FromFrob) :
    unit X.absolute ≫ σ = 𝟙 X.structureModule ↔
      ∀ U (s : X.obj U), sectionsOf σ U (s ^ 2) = s :=
  ⟨fun h U s => congrArg (fun f : X.structureModule ⟶ X.structureModule => f.app U s) h,
    fun h => Modules.ext h⟩

theorem retract_iff_one (σ : X.FromFrob) :
    unit X.absolute ≫ σ = 𝟙 X.structureModule ↔ ∀ U, sectionsOf σ U 1 = 1 := by
  rw [retract_iff]
  refine ⟨fun h U => by simpa only [one_pow] using h U 1, ?_⟩
  intro h U s
  simpa only [pow_one, mul_one, h U] using sectionsOf_linear σ U s 1

/-- Both composites have the same sections. Naturality of Frobenius
identifies the two scalar actions. -/
def exchange (f : X ⟶ Y) :
    push f ⋙ push Y.absolute ≅ push X.absolute ⋙ push f :=
  NatIso.ofComponents (fun M => {
    hom := {
      app U := {
        toFun s := s
        map_add' _ _ := rfl
        map_smul' r s := congrArg (fun t : X.obj (preimage f.cont U) =>
          t • (show M.obj (preimage f.cont U) from s)) (map_pow (f.app U) r 2) }
      natural _ _ := rfl }
    inv := {
      app U := {
        toFun s := s
        map_add' _ _ := rfl
        map_smul' r s := congrArg (fun t : X.obj (preimage f.cont U) =>
          t • (show M.obj (preimage f.cont U) from s)) (map_pow (f.app U) r 2).symm }
      natural _ _ := rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

/-- The commutative diagram in modules on the target. -/
def Along (f : X ⟶ Y) (σ : X.FromFrob) (ψ : Y.FromFrob) : Prop :=
  ψ ≫ unit f = (push Y.absolute).map (unit f) ≫
    (exchange f).hom.app X.structureModule ≫ (push f).map σ

theorem along_iff (f : X ⟶ Y) (σ : X.FromFrob) (ψ : Y.FromFrob) :
    Along f σ ψ ↔ ∀ U (s : Y.obj U),
      f.app U (sectionsOf ψ U s) = sectionsOf σ _ (f.app U s) :=
  ⟨fun h U s => congrArg (fun l : (push Y.absolute).obj Y.structureModule ⟶
    (push f).obj X.structureModule => l.app U s) h, fun h => Modules.ext h⟩

theorem Along.comp {f : X ⟶ Y} {g : Y ⟶ Z} {σ : X.FromFrob} {ψ : Y.FromFrob}
    {τ : Z.FromFrob} (hf : Along f σ ψ) (hg : Along g ψ τ) : Along (f ≫ g) σ τ := by
  apply (along_iff _ _ _).mpr
  intro U s
  exact (congrArg (f.app _) ((along_iff _ _ _).mp hg U s)).trans
    ((along_iff _ _ _).mp hf _ _)

#print axioms twist
#print axioms retract_iff
#print axioms retract_iff_one
#print axioms exchange
#print axioms along_iff
#print axioms Along.comp

end
end FrobBridge.Space
