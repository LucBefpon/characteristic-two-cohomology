import SpringerLineMaps
import SpringerSectionSheaf

/-!
# The affine comparison on morphisms and isomorphism classes

An O-linear map of line sheaves is equivalent to a linear map of their
global sections. All isomorphism classes of the release's tensor-invertible
modules occur and their equality is exactly isomorphism of sheaves.
-/
noncomputable section
namespace SpringerAffine.LineSheaf
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open _root_.PhaseTwo.ManuscriptPicard.Lines
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

variable {R : Type} [CommRing R] [IsDomain R] {S T P : LineSheaf R}
    {U V : Open R} {p : Space R} {x : F R}

structure Hom (S T : LineSheaf R) where
  map : ∀ U, S.Sec U →ₗ[R] T.Sec U
  res : ∀ {U V} (h : V ≤ U) (s : S.Sec U), map V (S.res h s) = T.res h (map U s)
  smul : ∀ {U} (a : Functions U) (s : S.Sec U), map U (a • s) = a • map U s

namespace Hom

def id (S : LineSheaf R) : Hom S S := ⟨fun _ => LinearMap.id,fun {_ _} _ _ => rfl,
  fun {_} _ _ => rfl⟩

def comp (g : Hom T P) (f : Hom S T) : Hom S P where
  map U := (g.map U).comp (f.map U)
  res h s := by rw [LinearMap.comp_apply,LinearMap.comp_apply,f.res,g.res]
  smul a s := by rw [LinearMap.comp_apply,LinearMap.comp_apply,f.smul,g.smul]

theorem ext {f g : Hom S T} (he : f.map ⊤ = g.map ⊤) : f = g := by
  have e : f.map = g.map := by
    funext U
    apply LinearMap.ext
    intro s
    by_cases hu : generic R ∈ U
    · obtain ⟨a,ha,t,ht⟩ := S.genericFrame.denominator s hu
      apply cancel_smul (nz ha)
      rw [← map_smul,← map_smul,←ht,f.res,g.res,he]
    exact empty hu _ _
  cases f
  cases g
  cases e
  rfl

theorem extend (f : Γ S →ₗ[R] Γ T) : ∃! g : Hom S T, g.map ⊤ = f := by
  let b := S.genericFrame
  let d := T.genericFrame
  obtain ⟨c,hc⟩ := b.multiplier d f
  choose g hg using fun (U : Open R) (s : S.Sec U) => b.regular_map d f hc s
  let u (U : Open R) : S.Sec U →ₗ[R] T.Sec U :=
    { toFun := g U
      map_add' := fun s t => ext_values d fun h => by rw [hg,map_add,map_add,hg,hg,mul_add]
      map_smul' := fun a s => ext_values d fun h => by
        rw [RingHom.id_apply,hg,map_smul,map_smul,hg,mul_smul_comm] }
  have hn (U V : Open R) (h : V ≤ U) (s : S.Sec U) :
      g V (S.res h s) = T.res h (g U s) := by
    apply ext_values d
    intro hv
    rw [hg,d.natural,b.natural,hg]
  have hm (U : Open R) (a : Functions U) (s : S.Sec U) : g U (a • s) = a • g U s := by
    apply ext_values d
    intro hu
    rw [hg,b.smul,d.smul,hg,mul_left_comm]
  have he : u ⊤ = f := LinearMap.ext fun s => d.atTop_injective
    ((hg ⊤ s trivial).trans (hc s).symm)
  exact ⟨⟨u,fun {_ _} => hn _ _,fun {_} => hm _⟩,he,fun _ hh => ext (hh.trans he.symm)⟩

theorem bijective : Function.Bijective (fun f : Hom S T => f.map ⊤) :=
  ⟨fun _ _ => ext,fun f => (extend f).exists⟩

end Hom

structure Isomorphism (S T : LineSheaf R) where
  hom : Hom S T
  inv : Hom T S
  left : inv.comp hom = Hom.id S
  right : hom.comp inv = Hom.id T

def Isomorphism.sections (e : Isomorphism S T) (U : Open R) : S.Sec U ≃ₗ[R] T.Sec U where
  toFun := e.hom.map U
  invFun := e.inv.map U
  left_inv t := congrArg (fun f : Hom S S => f.map U t) e.left
  right_inv t := congrArg (fun f : Hom T T => f.map U t) e.right
  map_add' := map_add _
  map_smul' := map_smul _

theorem lift_iso (e : Γ S ≃ₗ[R] Γ T) : ∃ i : Isomorphism S T, i.hom.map ⊤ = e.toLinearMap := by
  obtain ⟨f,hf,_⟩ := Hom.extend e.toLinearMap
  obtain ⟨g,hg,_⟩ := Hom.extend e.symm.toLinearMap
  refine ⟨⟨f,g,Hom.ext ?_,Hom.ext ?_⟩,hf⟩
  · change (g.map ⊤).comp (f.map ⊤) = LinearMap.id
    rw [hf,hg]
    exact LinearMap.ext fun _ => e.symm_apply_apply _
  change (f.map ⊤).comp (g.map ⊤) = LinearMap.id
  rw [hf,hg]
  exact LinearMap.ext fun _ => e.apply_symm_apply _

def cls (S : LineSheaf R) : Pic R := Lines.mk S.genericFrame.line

theorem cls_iff : S.cls = T.cls ↔ Nonempty (Isomorphism S T) := by
  rw [cls,cls,Lines.eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨(lift_iso e).choose⟩,fun ⟨e⟩ => ⟨e.sections ⊤⟩⟩

theorem sheaf_iff {M : Type} [AddCommGroup M] [Module R M] :
    Line R M ↔ ∃ S : LineSheaf R, Nonempty (M ≃ₗ[R] Γ S) := by
  constructor
  · intro h
    obtain ⟨I,⟨e⟩⟩ := line_iff.mp h
    let L := fromIdeal I
    have htop : L.space ⊤ = I.val := on_top I.val
    exact ⟨L.sheaf,⟨e.trans ((LinearEquiv.ofEq _ _ htop).symm.trans
      (L.evalEquiv (U := ⊤) trivial).symm)⟩⟩
  rintro ⟨S,⟨e⟩⟩
  exact line_iff.mpr ⟨S.genericFrame.fractional.global,
    ⟨e.trans (S.genericFrame.coordinates (U := ⊤) trivial)⟩⟩

theorem onto (x : Pic R) : ∃ S : LineSheaf R, S.cls = x := by
  refine Quotient.inductionOn x ?_
  intro X
  obtain ⟨S,⟨e⟩⟩ := sheaf_iff.mp X.line
  exact ⟨S,(Lines.eq_iff S.genericFrame.line X.line).mpr ⟨e.symm⟩⟩

#print axioms Hom.bijective
#print axioms lift_iso
#print axioms cls_iff
#print axioms sheaf_iff
#print axioms onto
end SpringerAffine.LineSheaf
