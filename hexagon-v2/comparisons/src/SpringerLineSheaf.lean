import SpringerRegularFunctions

/-!
# Line bundles as locally free sheaves of rank one on Spec R

This is an explicit all-opens interface for the comparison. The
module over each ring of functions, restrictions over those rings,
arbitrary gluing with uniqueness, and local bases are the only data.
No embedding into fractions or generation by global sections is assumed.
-/
noncomputable section
namespace SpringerAffine
open PrimeSpectrum TopologicalSpace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 140000

structure LineSheaf (R : Type) [CommRing R] [IsDomain R] where
  Sec : Open R → Type
  [add : ∀ U, AddCommGroup (Sec U)]
  [moduleR : ∀ U, Module R (Sec U)]
  [moduleO : ∀ U, Module (Functions U) (Sec U)]
  [tower : ∀ U, IsScalarTower R (Functions U) (Sec U)]
  res : ∀ {U V : Open R}, V ≤ U → Sec U →ₗ[R] Sec V
  res_id : ∀ {U : Open R} (s : Sec U), res le_rfl s = s
  res_comp : ∀ {U V W : Open R} (h : V ≤ U) (k : W ≤ V) (s : Sec U),
    res k (res h s) = res (k.trans h) s
  res_smul : ∀ {U V : Open R} (h : V ≤ U) (a : Functions U) (s : Sec U),
    res h (a • s) = cut h a • res h s
  glue : ∀ {U : Open R} {ι : Type} (V : ι → Open R) (h : ∀ i, V i ≤ U),
    (∀ p ∈ U, ∃ i, p ∈ V i) →
    ∀ s : ∀ i, Sec (V i),
    (∀ i j, res (show V i ⊓ V j ≤ V i from inf_le_left) (s i) = res inf_le_right (s j)) →
    ∃! t : Sec U, ∀ i, res (h i) t = s i
  locally_free : ∀ p : Space R, ∃ U : Open R, p ∈ U ∧ ∃ t : Sec U, ∀ V : Open R,
    ∀ h : V ≤ U, Function.Bijective (fun a : Functions V => a • res h t)

attribute [instance] LineSheaf.add LineSheaf.moduleR LineSheaf.moduleO LineSheaf.tower

variable {R : Type} [CommRing R] [IsDomain R] {U V W : Open R} {p : Space R}

theorem cut_injective (h : V ≤ U) (hv : generic R ∈ V) : Function.Injective (cut h) := by
  intro a b e
  exact functions_ext ⟨_,h hv⟩ (congrArg (fun z : Functions V => z.val ⟨_,hv⟩) e)

namespace LineSheaf
variable {S : LineSheaf R} {s t : S.Sec U}

/-- The same basis must work on every subopen. -/
def IsBasis (t : S.Sec U) : Prop :=
  ∀ V : Open R, ∀ h : V ≤ U, Function.Bijective (fun a : Functions V => a • S.res h t)

theorem basis_at (S : LineSheaf R) (p : Space R) :
    ∃ U : Open R, p ∈ U ∧ ∃ t : S.Sec U, IsBasis t := S.locally_free p

def trivialize (ht : IsBasis t) (h : V ≤ U) : Functions V ≃ₗ[R] S.Sec V :=
  LinearEquiv.ofBijective
    { toFun := fun a : Functions V => a • S.res h t
      map_add' := fun a b => add_smul a b _
      map_smul' := fun r a => smul_assoc r a _ } (ht V h)

theorem trivialize_apply (ht : IsBasis t) (h : V ≤ U) (a : Functions V) :
    trivialize ht h a = a • S.res h t := rfl

theorem coord_res (ht : IsBasis t) (h : V ≤ U) (k : W ≤ V) (s : S.Sec V) :
    (trivialize ht (k.trans h)).symm (S.res k s) = cut k ((trivialize ht h).symm s) := by
  apply (trivialize ht (k.trans h)).injective
  rw [LinearEquiv.apply_symm_apply,trivialize_apply,← S.res_comp h k,← S.res_smul]
  exact congrArg (S.res k) ((trivialize ht h).apply_symm_apply s).symm

theorem coord_smul (ht : IsBasis t) (h : V ≤ U) (a : Functions V) (s : S.Sec V) :
    (trivialize ht h).symm (a • s) = a * ((trivialize ht h).symm s) := by
  apply (trivialize ht h).injective
  rw [LinearEquiv.apply_symm_apply,trivialize_apply,mul_smul]
  exact congrArg (a • ·) ((trivialize ht h).apply_symm_apply s).symm

theorem separated (he : ∀ p ∈ U, ∃ (V : Open R) (_ : p ∈ V) (h : V ≤ U),
    S.res h s = S.res h t) : s = t := by
  choose V hv h e using fun p : U => he p.val p.property
  have g := S.glue V h (fun p hp => ⟨⟨p,hp⟩,hv _⟩) (fun i => S.res (h i) t)
    (fun i j => by rw [S.res_comp,S.res_comp])
  exact g.unique e (fun _ => rfl)

theorem empty (hu : generic R ∉ U) (s t : S.Sec U) : s = t :=
  separated fun _ hp => (hu (generic_mem hp)).elim

theorem res_injective (S : LineSheaf R) (h : V ≤ U) (hv : generic R ∈ V) :
    Function.Injective (S.res h) := by
  intro s t e
  apply separated
  intro p hp
  obtain ⟨W,hw,b,hb⟩ := S.basis_at p
  let P := U ⊓ W
  have hi : P ≤ W := inf_le_right
  have hj : P ≤ U := inf_le_left
  have hk : P ⊓ V ≤ P := inf_le_left
  refine ⟨P,⟨hp,hw⟩,hj,?_⟩
  apply (trivialize hb hi).symm.injective
  apply cut_injective hk ⟨⟨h hv,generic_mem hw⟩,hv⟩
  rw [←coord_res,←coord_res,S.res_comp,S.res_comp]
  have he := congrArg (S.res (show P ⊓ V ≤ V from inf_le_right)) e
  rw [S.res_comp,S.res_comp] at he
  rw [he]

#print axioms trivialize
#print axioms coord_res
#print axioms separated
#print axioms res_injective
end LineSheaf
end SpringerAffine
