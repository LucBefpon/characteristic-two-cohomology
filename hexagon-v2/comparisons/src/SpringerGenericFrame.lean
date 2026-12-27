import SpringerLineSheaf

/-!
# Rational coordinates on an arbitrary affine line bundle

A frame around the generic point suffices. The image inside the
function field is characterized by the sheaf axiom, and any local
basis gives a fractional frame for that image.
-/
noncomputable section
namespace SpringerAffine.LineSheaf
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard.Grading _root_.PhaseTwo.ManuscriptPicard.Lines
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {R : Type} [CommRing R] [IsDomain R] {S : LineSheaf R}
    {U V : Open R} {p : Space R} {x : F R}

structure GenericFrame (S : LineSheaf R) where
  chart : Open R
  present : generic R ∈ chart
  basis : S.Sec chart
  isBasis : IsBasis basis

theorem hasFrame (S : LineSheaf R) : Nonempty (GenericFrame S) := by
  obtain ⟨U,hu,t,ht⟩ := S.basis_at (generic R)
  exact ⟨⟨U,hu,t,ht⟩⟩

def genericFrame (S : LineSheaf R) : GenericFrame S := (hasFrame S).some

namespace GenericFrame
variable (b : GenericFrame S)

def value (hu : generic R ∈ U) : S.Sec U →ₗ[R] F R where
  toFun s := ((trivialize b.isBasis (show U ⊓ b.chart ≤ b.chart from inf_le_right)).symm
      (S.res inf_le_left s)).val ⟨_,hu,b.present⟩
  map_add' s t := by rw [map_add,map_add]; rfl
  map_smul' c s := by rw [map_smul,map_smul]; rfl

theorem injective (hu : generic R ∈ U) : Function.Injective (b.value hu) := by
  intro s t e
  apply S.res_injective (show U ⊓ b.chart ≤ U from inf_le_left) ⟨hu,b.present⟩
  apply (trivialize b.isBasis inf_le_right).symm.injective
  exact functions_ext (U := U ⊓ b.chart) ⟨_,hu,b.present⟩ e

theorem natural (h : V ≤ U) (hv : generic R ∈ V) (s : S.Sec U) :
    b.value hv (S.res h s) = b.value (h hv) s := by
  have k : V ⊓ b.chart ≤ U ⊓ b.chart := inf_le_inf h le_rfl
  have e := coord_res b.isBasis (show U ⊓ b.chart ≤ b.chart from inf_le_right)
    k (S.res inf_le_left s)
  rw [S.res_comp] at e
  change ((trivialize b.isBasis (show V ⊓ b.chart ≤ b.chart from inf_le_right)).symm
    (S.res inf_le_left (S.res h s))).val ⟨_,hv,b.present⟩ = _
  rw [S.res_comp]
  exact congrArg (fun z : Functions (V ⊓ b.chart) => z.val ⟨_,hv,b.present⟩) e

theorem smul (hu : generic R ∈ U) (s : S.Sec U) (a : Functions U) :
    b.value hu (a • s) = a.val ⟨_,hu⟩ * b.value hu s := by
  change ((trivialize b.isBasis (show U ⊓ b.chart ≤ b.chart from inf_le_right)).symm
    (S.res inf_le_left (a • s))).val ⟨_,hu,b.present⟩ = _
  rw [S.res_smul,coord_smul]
  rfl

def image (U : Open R) : Submodule R (F R) where
  carrier := {x | ∀ h : generic R ∈ U, ∃ s, b.value h s = x}
  zero_mem' h := ⟨0,map_zero _⟩
  add_mem' hx hy h := by
    obtain ⟨s,rfl⟩ := hx h
    obtain ⟨t,rfl⟩ := hy h
    exact ⟨s+t,map_add _ _ _⟩
  smul_mem' r x hx h := by
    obtain ⟨s,rfl⟩ := hx h
    exact ⟨r • s,map_smul _ _ _⟩

theorem mem (hu : generic R ∈ U) : x ∈ b.image U ↔ ∃ s, b.value hu s = x :=
  ⟨fun h => h hu,fun h _ => h⟩

theorem shrink (h : V ≤ U) : b.image U ≤ b.image V := by
  intro x hx hv
  obtain ⟨s,rfl⟩ := hx (h hv)
  exact ⟨S.res h s,b.natural h hv s⟩

theorem assemble (h : ∀ p ∈ U, ∃ V : Open R, p ∈ V ∧ V ≤ U ∧ x ∈ b.image V) :
    x ∈ b.image U := by
  intro hu
  choose W hw k e using fun p : U => h p.val p.property
  have hn (p : U) := generic_mem (hw p)
  choose s hs using fun p : U => (b.mem (hn p)).mp (e p)
  have hag (i j : U) : S.res (show W i ⊓ W j ≤ W i from inf_le_left) (s i) =
      S.res inf_le_right (s j) := by
    have hq : generic R ∈ W i ⊓ W j := ⟨hn i,hn j⟩
    exact b.injective hq (((b.natural inf_le_left hq (s i)).trans (hs i)).trans
      ((b.natural inf_le_right hq (s j)).trans (hs j)).symm)
  obtain ⟨t,ht,_⟩ := S.glue W k (fun p hp => ⟨⟨p,hp⟩,hw _⟩) s hag
  refine ⟨t,?_⟩
  let i : U := ⟨_,hu⟩
  exact (b.natural (k i) (hn i) t).symm.trans
    ((congrArg (b.value (hn i)) (ht i)).trans (hs i))

theorem basis_nonzero (hu : generic R ∈ U) {t : S.Sec U} (ht : IsBasis t) :
    b.value hu t ≠ 0 := by
  intro he
  have hz := b.injective hu (he.trans (map_zero _).symm)
  have ho : (1 : Functions U) = 0 := (ht U le_rfl).injective (by rw [one_smul,zero_smul,S.res_id,hz])
  exact one_ne_zero (congrArg (fun z : Functions U => z.val ⟨_,hu⟩) ho)

theorem local_frame (hu : generic R ∈ U) {t : S.Sec U} (ht : IsBasis t) :
    Frame b.image U (b.value hu t) := by
  refine ⟨b.basis_nonzero hu ht,?_⟩
  intro V h z
  constructor
  · intro hz hv
    let a : Functions V := ⟨fun _ => z,z,hz,rfl⟩
    exact ⟨a • S.res h t,by rw [b.smul,b.natural]⟩
  intro hz
  by_cases hv : generic R ∈ V
  · obtain ⟨s,hs⟩ := hz hv
    obtain ⟨a,rfl⟩ := (ht V h).surjective s
    rw [b.smul,b.natural] at hs
    rw [← mul_right_cancel₀ (b.basis_nonzero hu ht) hs]
    exact functions_reg a _
  exact fun _ hp => (hv (generic_mem hp)).elim

def fractional : Fractional R where
  space := b.image
  shrink := fun _ _ => b.shrink
  assemble := fun _ _ => b.assemble
  chart p := by
    obtain ⟨U,hp,t,ht⟩ := S.basis_at p
    exact ⟨U,hp,_,b.local_frame (generic_mem hp) ht⟩

def coordinates (hu : generic R ∈ U) : S.Sec U ≃ₗ[R] b.image U :=
  (LinearEquiv.ofInjective (b.value hu) (b.injective hu)).trans
    (LinearEquiv.ofEq _ _ (Submodule.ext fun _ => (b.mem hu).symm))

include b in
theorem line : Line R (S.Sec ⊤) :=
  line_iff.mpr ⟨b.fractional.global,⟨b.coordinates (show generic R ∈ (⊤ : Open R) from trivial)⟩⟩

#print axioms natural
#print axioms assemble
#print axioms local_frame
#print axioms coordinates
#print axioms line
end GenericFrame
end SpringerAffine.LineSheaf
