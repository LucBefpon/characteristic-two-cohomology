import SpringerLineSheaf

/-!
# Constructing an actual line sheaf from a fractional line

The sections are functions on the given open. This handles the empty
open without a separate convention in the restriction maps. A frame
of the fractional line is a basis over the ring of regular functions.
-/
noncomputable section
namespace SpringerAffine.Fractional
open PrimeSpectrum TopologicalSpace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000

variable {R : Type} [CommRing R] [IsDomain R] {U V : Open R} {x : F R} (S : Fractional R)

def sections (U : Open R) : Submodule (Functions U) (U → F R) where
  carrier := {s | ∃ x ∈ S.space U, s = fun _ => x}
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(S.space U).add_mem hx hy,rfl⟩
  zero_mem' := ⟨_,(S.space U).zero_mem,rfl⟩
  smul_mem' a := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,e⟩ := a.property
    refine ⟨_,S.multiply hz hx,funext fun p => ?_⟩
    change a.val p * x = z * x
    rw [e]

def make (hx : x ∈ S.space U) : S.sections U := ⟨fun _ => x,x,hx,rfl⟩

def restrictionMap (h : V ≤ U) : S.sections U →ₗ[R] S.sections V where
  toFun s := ⟨fun p => s.val ⟨_,h p.property⟩,by
    obtain ⟨x,hx,e⟩ := s.property
    exact ⟨x,S.shrink h hx,by rw [e]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem value_mem (s : S.sections U) (p : U) : s.val p ∈ S.space U := by
  obtain ⟨_,hx,e⟩ := s.property
  rw [e]
  exact hx

theorem value_eq (s : S.sections U) (p q : U) : s.val p = s.val q := by
  obtain ⟨_,_,e⟩ := s.property
  rw [e]

def evalEquiv (hu : generic R ∈ U) : S.sections U ≃ₗ[R] S.space U where
  toFun s := ⟨_,S.value_mem s ⟨_,hu⟩⟩
  invFun x := S.make x.property
  left_inv s := Subtype.ext (funext fun p => S.value_eq s _ p)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unique {ι : Type} (V : ι → Open R) (h : ∀ i, V i ≤ U)
    (hc : ∀ p ∈ U, ∃ i, p ∈ V i) {s t : S.sections U}
    (he : ∀ i, S.restrictionMap (h i) s = S.restrictionMap (h i) t) : s = t := by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨i,hi⟩ := hc _ p.property
  exact congrArg (fun v : S.sections (V i) => v.val ⟨_,hi⟩) (he i)

theorem glue {ι : Type} (V : ι → Open R) (h : ∀ i, V i ≤ U)
    (hc : ∀ p ∈ U, ∃ i, p ∈ V i) (s : ∀ i, S.sections (V i))
    (he : ∀ i j, S.restrictionMap (show V i ⊓ V j ≤ V i from inf_le_left) (s i) =
      S.restrictionMap inf_le_right (s j)) :
    ∃! t : S.sections U, ∀ i, S.restrictionMap (h i) t = s i := by
  suffices hg : ∃ t : S.sections U, ∀ i, S.restrictionMap (h i) t = s i by
    obtain ⟨t,ht⟩ := hg
    exact ⟨t,ht,fun _ hs => S.unique V h hc (fun i => (hs i).trans (ht i).symm)⟩
  by_cases hu : generic R ∈ U
  · obtain ⟨i,hi⟩ := hc _ hu
    let x := (s i).val ⟨_,hi⟩
    have hx (j : ι) (q : V j) : x = (s j).val q := by
      have hj := generic_mem q.property
      have hh : generic R ∈ V i ⊓ V j := ⟨hi,hj⟩
      exact (congrArg (fun v : S.sections (V i ⊓ V j) => v.val ⟨_,hh⟩) (he i j)).trans
        (S.value_eq (s j) ⟨_,hj⟩ q)
    have hm : x ∈ S.space U := by
      apply S.assemble
      intro p hp
      obtain ⟨j,hj⟩ := hc p hp
      exact ⟨_,hj,h j,(hx j ⟨p,hj⟩).symm ▸ S.value_mem (s j) ⟨p,hj⟩⟩
    exact ⟨S.make hm,fun j => Subtype.ext (funext (hx j))⟩
  exact ⟨0,fun i => Subtype.ext (funext fun q => (hu (generic_mem (h i q.property))).elim)⟩

theorem basis (hx : Frame S.space U x) (h : V ≤ U) :
    Function.Bijective (fun a : Functions V => a • S.restrictionMap h (S.make (hx.mem le_rfl))) := by
  constructor
  · intro a b e
    exact Subtype.ext (funext fun p => mul_right_cancel₀ hx.1
      (congrArg (fun s : S.sections V => s.val p) e))
  intro s
  obtain ⟨z,hz,e⟩ := s.property
  let a : Functions V := ⟨fun _ => z/x,_,(hx.iff_div h).mp hz,rfl⟩
  refine ⟨a,Subtype.ext ?_⟩
  rw [e]
  exact funext fun _ => div_mul_cancel₀ z hx.1

def sheaf : LineSheaf R where
  Sec U := S.sections U
  res := fun h => S.restrictionMap h
  res_id _ := rfl
  res_comp _ _ _ := rfl
  res_smul _ _ _ := rfl
  glue := fun V h => S.glue V h
  locally_free p := by
    obtain ⟨U,hp,x,hx⟩ := S.chart p
    exact ⟨U,hp,S.make (hx.mem le_rfl),fun _ h => S.basis hx h⟩

#print axioms evalEquiv
#print axioms glue
#print axioms basis
#print axioms sheaf
end SpringerAffine.Fractional
