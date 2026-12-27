import PhaseTwo.GaloisLayerCut
import PhaseTwo.GroundSequenceSum

/-! # The projection on a newly inserted summand -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (d : Decomposition V P Q)

theorem Decomposition.projection_exists {S : Finset d.I} {i : d.I} (hi : i ∉ S) :
    ∃ f : Piece P Q →ₗ[K] d.space i,
      (∀ z : d.space i, f z.val = z) ∧
      (∀ z ∈ d.partSum (insert i S), f z = 0 ↔ z ∈ d.partSum S) ∧
      ∀ u z, z ∈ d.partSum (insert i S) →
        (f (d.pair.layer.action u z)).val = d.pair.layer.action u (f z).val := by
  have hz : ∀ z : d.space i, z.val ∈ d.partSum S → (LinearMap.id : _ →ₗ[K] _) z = 0 := by
    intro z h
    exact Subtype.ext (Submodule.disjoint_def.mp (d.partSum_disjoint hi) z.val z.property h)
  obtain ⟨f,hf,he⟩ := GroundSequence.extend_vanishing (T := d.partSum S)
    (Q := d.space i) LinearMap.id hz
  have hfix (z) (h : z ∈ d.space i) : (f z).val = z := congrArg Subtype.val (he ⟨z,h⟩)
  have hs : d.partSum (insert i S) = d.space i ⊔ d.partSum S := Finset.sup_insert
  refine ⟨f,he,?_,?_⟩
  · intro z h
    refine ⟨fun h0 => ?_,hf z⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hs.le h)
    rw [map_add,hf y hy,add_zero] at h0
    have hx0 : x = 0 := (hfix x hx).symm.trans (congrArg Subtype.val h0)
    rwa [hx0,zero_add]
  intro u z h
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hs.le h)
  rw [map_add,map_add,hf _ (d.partSum_stable S u y hy),add_zero,hfix _ (d.stable i u x hx),
    map_add,hf y hy,add_zero,hfix x hx]

theorem Decomposition.next {S : Finset d.I} {i : d.I} (hi : i ∉ S) :
    Nonempty (Factor V d.pair.layer (d.cut S) (d.cut (insert i S)) (d.space i)) := by
  obtain ⟨f,hf,hk,ha⟩ := d.projection_exists hi
  let T := insert i S
  let π := (project P Q).comp (Submodule.inclusion (d.cut_le T))
  have hm (x : d.cut T) : π x ∈ d.partSum T := x.property.choose_spec
  refine ⟨⟨d.cut_mono (Finset.subset_insert _ _),d.cut_stable T,f.comp π,?_,?_,?_⟩⟩
  · intro z
    obtain ⟨x,he⟩ := project_onto P Q z.val
    have hx : x.val ∈ d.cut T :=
      ⟨x.property,he.symm ▸ (show z.val ∈ d.partSum T from
        (Finset.le_sup (f := d.space) (Finset.mem_insert_self i S)) z.property)⟩
    refine ⟨⟨x.val,hx⟩,?_⟩
    change f (project P Q x) = z
    rw [he,hf]
  · intro x
    exact (hk _ (hm x)).trans ⟨fun he => ⟨d.cut_le T x.property,he⟩,fun he => he.choose_spec⟩
  intro u x
  let y := Submodule.inclusion (d.cut_le T) x
  refine Eq.trans ?_ (ha u (π x) (hm x))
  change (f (project P Q ⟨V.action u x.val,_⟩)).val =
    (f (d.pair.layer.action u (project P Q y))).val
  rw [d.pair.act_project]
  exact congrArg (fun t : Q => (f (project P Q t)).val) (Subtype.ext (d.pair.act_level u y).symm)

end PhaseTwo.GaloisLayer
