import Char2AtlasSheafOperator

/-! Translated domains, root coefficients and uniqueness directly on
the independently supplied rings of sections. -/
namespace Char2Atlas.GivenSheaf.Cover
open TopologicalSpace CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K E Y ι R A : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {U V O : Opens Y} {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T)
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    (α : Action X P.stalks)

def pullTo (g : G.Point K) (h : ∀ y ∈ V, α.move g y ∈ U) : P.obj U →ₐ[K] P.obj V :=
  (a.equiv V).symm.toAlgHom.comp ((α.pullTo g h).comp (a.equiv U).toAlgHom)

theorem pullTo_apply (g : G.Point K) (h : ∀ y ∈ V, α.move g y ∈ U) (s : P.obj U) :
    a.equiv V (a.pullTo α g h s) = α.pullTo g h (a.equiv U s) :=
  (a.equiv V).apply_symm_apply _

def conjugateAt (g : G.Point K) (σ : P.FMap) (U : Opens Y) (s : P.obj U) : P.obj U :=
  a.pullTo α g (V := U) (U := α.pre g⁻¹ U) (fun y hy => by
    change α.move g⁻¹ (α.move g y) ∈ U
    rwa [α.undo]) (σ.app _ (a.pullTo α g⁻¹ (V := α.pre g⁻¹ U) (fun _ h => h) s))

theorem conjugate_apply (g : G.Point K) (σ : Operator P.stalks 1) (s : P.obj U) :
    a.equiv U (a.conjugateAt α g (a.transfer σ) U s) =
      α.conjugateAt g σ U (a.equiv U s) := by
  unfold conjugateAt
  rw [a.pullTo_apply, a.transfer_apply]
  exact congrArg (α.pullTo g (V := U) (U := α.pre g⁻¹ U) (fun y hy => by
    change α.move g⁻¹ (α.move g y) ∈ U
    rwa [α.undo])) (congrArg (σ.app _)
      (a.pullTo_apply α g⁻¹ (V := α.pre g⁻¹ U) (fun _ h => h) s))

structure Canonical (a : P.Cover T) (α : Action X P.stalks) (d : F.Data) (σ : P.FMap) : Prop where
  one : ∀ U, σ.app U 1 = 1
  torus : ∀ (t : TorusPoints K F.rank) U (s : P.obj U),
    a.conjugateAt α (F.T.τ t) σ U s = σ.app U s
  root : ∀ r ∈ simpleRoots d.roots, ∀ u : d.Root r, ∃ V : P.FMap,
    ∀ (t : K) U (s : P.obj U),
      a.conjugateAt α (u.plus.u t) σ U s = σ.app U s + V.app U (t • s)

theorem canonical {σ : Operator P.stalks 1} (hc : α.Canonical d σ) :
    a.Canonical α d (a.transfer σ) := by
  constructor
  · intro U
    apply (a.equiv U).injective
    rw [a.transfer_apply, map_one, hc.one]
  · intro t U s
    apply (a.equiv U).injective
    rw [a.conjugate_apply, hc.torus, a.transfer_apply]
  · intro r hr u
    obtain ⟨V', hv⟩ := hc.root r hr u
    refine ⟨a.transfer V', fun t U s => ?_⟩
    apply (a.equiv U).injective
    rw [a.conjugate_apply, hv, map_add, a.transfer_apply, a.transfer_apply, map_smul (a.equiv U) t s]

theorem coords (o : P.Patch R O) (r : R) :
    a.equiv O (o.coord r) = baseOn o.identification.regular le_rfl r :=
  sec_ext fun x => o.value ⟨x.val, x.property⟩ r

theorem unique [PreirreducibleSpace Y] (o : P.Patch R O) (ho : (O : Set Y).Nonempty)
    (σ : Operator P.stalks 1) (τ : P.FMap)
    (h : ∀ r, τ.app O (o.coord r) = (a.transfer σ).app O (o.coord r)) :
    τ = a.transfer σ := by
  have eq : a.realize τ = σ := by
    apply o.identification.orbitOpen.unique ho
    intro r
    rw [← a.coords o, a.realize_apply, h, a.transfer_apply]
  have happ : τ.app = (a.transfer σ).app := by
    funext U
    apply AddMonoidHom.ext
    intro s
    apply (a.equiv U).injective
    rw [← a.realize_apply, eq, a.transfer_apply]
  generalize a.transfer σ = v at *
  cases τ
  cases v
  congr

end
end Char2Atlas.GivenSheaf.Cover
