import Char2AtlasBoundary

/-! The B-canonical identities on the sheaf, with translated open domains.
The first-order coefficient is itself one natural map on the whole space. -/
namespace Char2Atlas
open TopologicalSpace
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptEmbedding (translate RationalCanonical)
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_mul translate_one)
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E} {U V : Opens Y}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {σ : Operator L 1} {D : E →+ E}

namespace Action
variable (α : Action X L)

def pre (g : G.Point K) (U : Opens Y) : Opens Y :=
  ⟨α.move g ⁻¹' (U : Set Y), U.isOpen.preimage (α.cont g)⟩

def pullTo (g : G.Point K) (h : ∀ y ∈ V, α.move g y ∈ U) : Sec L U →ₐ[K] Sec L V where
  toFun s := ⟨fun y => translate X E g (s.val ⟨α.move g y.val, h _ y.property⟩), by
    intro x
    obtain ⟨W, hw, _, he⟩ := sec_locally s ⟨α.move g x.val, h _ x.property⟩
    exact ⟨V ⊓ α.pre g W, ⟨x.property, hw⟩, inf_le_left, fun y hy =>
      congrArg (translate X E g) (he ⟨_, h _ y.property⟩ hy.2)⟩,
    fun y => α.pull g y.val _ (sec_mem s ⟨_, h _ y.property⟩)⟩
  map_zero' := sec_ext fun _ => map_zero _
  map_one' := sec_ext fun _ => map_one _
  map_add' _ _ := sec_ext fun _ => map_add _ _ _
  map_mul' _ _ := sec_ext fun _ => map_mul _ _ _
  commutes' k := sec_ext fun _ => (translate X E _).commutes k

def pullSection (g : G.Point K) (U : Opens Y) : Sec L U →ₐ[K] Sec L (α.pre g U) :=
  α.pullTo g (fun _ h => h)

theorem pull_natural (g : G.Point K) (i : V ≤ U) (s : Sec L U) :
    restrict (show α.pre g V ≤ α.pre g U from Set.preimage_mono i) (α.pullSection g U s) =
      α.pullSection g V (restrict i s) := rfl

def conjugateAt (g : G.Point K) (σ : Operator L 1) (U : Opens Y) (s : Sec L U) : Sec L U :=
  α.pullTo g (V := U) (U := α.pre g⁻¹ U) (fun y hy => by
    change α.move g⁻¹ (α.move g y) ∈ U
    rwa [α.undo]) (σ.app _ (α.pullSection g⁻¹ U s))

theorem conjugate_value (g : G.Point K)
    (hσ : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x))
    (s : Sec L U) (x : U) :
    (α.conjugateAt g σ U s).val x =
      translate X E g (D (translate X E g⁻¹ (s.val x))) := by
  let v : α.pre g⁻¹ U := ⟨α.move g x.val, by
    change α.move g⁻¹ (α.move g x.val) ∈ U
    rw [α.undo]; exact x.property⟩
  have eq : (⟨α.move g⁻¹ v.val, v.property⟩ : U) = x := Subtype.ext (α.undo _ _)
  change translate X E g ((σ.app _ (α.pullSection g⁻¹ U s)).val v) = _
  rw [hσ]
  exact congrArg (fun y : U => translate X E g (D (translate X E g⁻¹ (s.val y)))) eq

/-- In the root formula the scalar acts on the *input*. -/
structure Canonical (d : F.Data) (σ : Operator L 1) : Prop where
  one : σ.Normalized
  torus : ∀ (t : TorusPoints K F.rank) U (s : Sec L U), α.conjugateAt (F.T.τ t) σ U s = σ.app U s
  root : ∀ a ∈ simpleRoots d.roots, ∀ r : d.Root a, ∃ V : Operator L 1,
    ∀ (t : K) U (s : Sec L U),
      α.conjugateAt (r.plus.u t) σ U s = σ.app U s + V.app U (t • s)

theorem canonical {c : ∀ i, Affine L (T i)} (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (hd : RationalCanonical d X D)
    (hσ : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x)) :
    α.Canonical d σ := by
  have reg : Regular L D := by
    intro y z hz
    obtain ⟨i, p, rfl⟩ := cover y
    obtain ⟨W, hw, s, he⟩ := (c i).germ_surj p z hz
    rw [← he, ← hσ]
    exact sec_mem _ ⟨_, hw⟩
  refine ⟨fun U => sec_ext fun x => (hσ U 1 x).trans hd.one, ?_, ?_⟩
  · intro t U s
    apply sec_ext
    intro x
    rw [α.conjugate_value _ hσ, hd.torus, ← translate_mul, mul_inv_cancel, translate_one, hσ]
  · intro a ha r
    obtain ⟨V, hv, hroot⟩ := hd.root a ha r
    have hr : Regular L V := by
      intro y z hz
      let g := r.plus.u 1
      have hx := hroot 1 z
      rw [one_smul] at hx
      have hr' := α.pull g y _ (reg _ _ (α.inverse g y hz))
      have h : V z = translate X E g (D (translate X E g⁻¹ z)) - D z := by
        rw [hx, add_sub_cancel_left]
      rw [h]
      exact (L y).sub_mem hr' (reg _ _ hz)
    refine ⟨descend hv hr, fun t U s => sec_ext fun x => ?_⟩
    rw [α.conjugate_value _ hσ, hroot, Subalgebra.coe_add, Pi.add_apply, hσ, descend_apply]
    rfl

end Action
end
end Char2Atlas
