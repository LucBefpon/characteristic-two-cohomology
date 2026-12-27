import JointEightModel
import JointEightPullback

/-! The supplied field and the generic stalk can be different types.
The field identification comes from the stalk map of the given isomorphism. -/
noncomputable section
namespace JointEight
open TopologicalSpace Char2Atlas TargetBridge TargetBridge.LRS
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K E Y Z ι : Type} [Field K] [CharP K 2] [Field E] [Algebra K E]
    [TopologicalSpace Y] [TopologicalSpace Z] {P : LRS K Y} {S : GivenSheaf K E Z}
    {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E] (a : S.Cover T)
    {f : Hom P (model a)} (hf : f.IsOpenImmersion) (g : Generic P)

def readField : g.E →ₐ[K] E :=
  (S.stalks (f.pt g.η)).val.comp
    (AlgEquiv.ofBijective (f.map g.η) (hf.iso g.η)).symm.toAlgHom

theorem read_map (r : S.stalks (f.pt g.η)) :
    readField a hf g (f.map g.η r) = r.val :=
  congrArg Subtype.val ((AlgEquiv.ofBijective (f.map g.η) (hf.iso g.η)).symm_apply_apply r)

theorem read_onto : Function.Surjective (readField a hf g) := by
  intro z
  obtain ⟨i,h⟩ := a.cover (f.pt g.η)
  have hit (r : T i) : ∃ w, readField a hf g w = (r : E) :=
    ⟨_,read_map a hf g ⟨_,(a.charts i).le_at h r.property⟩⟩
  obtain ⟨u,v,_,e⟩ := IsFractionRing.div_surjective (T i) z
  obtain ⟨x,hx⟩ := hit u
  obtain ⟨y,hy⟩ := hit v
  refine ⟨x / y,?_⟩
  rw [map_div₀,hx,hy]
  exact e

def fieldEquiv : g.E ≃ₐ[K] E :=
  AlgEquiv.ofBijective _ ⟨(readField a hf g).injective,read_onto a hf g⟩

theorem field_pull {U : Opens Z} (m : (preimage f.cont U : Set Y).Nonempty)
    (s : S.obj U) :
    fieldEquiv a hf g (g.sheaf.gen m (f.pull U s)) =
      S.gen ⟨f.pt g.η,generic_mem (U := preimage f.cont U) g.point m⟩ s := by
  have hy : f.pt g.η ∈ U := generic_mem (U := preimage f.cont U) g.point m
  exact (congrArg (readField a hf g) (f.pull_germ g.η hy s)).trans
    (read_map a hf g ((model a).germ hy s))

variable (hs : Function.Surjective f.pt)

abbrev pulled (i : ι) := pullChart hf hs (modelChart a i)
abbrev inhabited (i : ι) := pullChart_nonempty hf hs (modelChart a i)
abbrev algebra (i : ι) := (pulled a hf hs i).image g (inhabited a hf hs i)

theorem field_coord (i : ι) (r : T i) :
    fieldEquiv a hf g ((pulled a hf hs i).imageMap g (inhabited a hf hs i) r) = (r : E) :=
  (field_pull a hf g (inhabited a hf hs i) ((a.patch i).coord r)).trans
    ((a.patch i).value _ r)

theorem algebra_eq (i : ι) :
    algebra a hf g hs i = (T i).map (fieldEquiv a hf g).symm.toAlgHom := by
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r,r.property,(fieldEquiv a hf g).symm_apply_eq.mpr (field_coord a hf g hs i r).symm⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,hr⟩,((fieldEquiv a hf g).symm_apply_eq.mpr
      (field_coord a hf g hs i ⟨r,hr⟩).symm).symm⟩

#print axioms fieldEquiv
#print axioms field_pull
#print axioms field_coord
#print axioms algebra_eq
end JointEight
end
