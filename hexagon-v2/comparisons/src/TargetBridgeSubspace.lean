import TargetBridgeAffineMap
import TargetBridgeImmersion

/-! An open subspace of an affine spectrum has the usual
universal property for maps landing in that open. This holds for any open W. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K Y Z D : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace D] {P : LRS K Y} {S : LRS K Z} {T : LRS K D}

theorem LRS.Hom.IsOpenImmersion.mono {i : Hom S P} (hi : i.IsOpenImmersion)
    {f g : Hom T S} (e : i.comp f = i.comp g) : f = g := by
  obtain ⟨p,hp,a,ha,ra⟩ := f
  obtain ⟨q,hq,b,hb,rb⟩ := g
  have eq : p = q := funext fun z => hi.emb.injective (congrArg (fun u => Hom.pt u z) e)
  subst q
  have ab : a = b := by
    funext z
    apply AlgHom.ext
    intro s
    obtain ⟨t,rfl⟩ := (hi.iso (p z)).2 s
    obtain ⟨U,m,u,rfl⟩ := P.rep (i.pt (p z)) t
    exact Hom.of_eq e z m m u
  subst b
  rfl

namespace openSpec
variable {R : Type} [CommRing R] (K) [Algebra K R]
    (W : Opens (PrimeSpectrum R))

def sub : Hom (openSpec K W) (Spec K R) where
  pt := Subtype.val
  cont := continuous_subtype_val
  map x := AlgHom.id K (Localization.AtPrime x.val.asIdeal)
  loc _ := ⟨fun _ h => h⟩
  regular := by
    apply regular_of_coords (Spec.chart K R).coord
      (Fractions.coord (Subtype.val : W → PrimeSpectrum R) K ⊤) _ _ (fun _ => trivial)
    · exact fun _ _ => rfl
    intro x t
    obtain ⟨a,b,hb,he⟩ := (Spec.chart K R).present ⟨x.val,trivial⟩ t
    exact ⟨a,b,((Spec.chart K R).unit _ _).mpr hb,he⟩

theorem sub_open : (sub K W).IsOpenImmersion :=
  ⟨W.isOpenEmbedding',fun _ => Function.bijective_id⟩

variable {K W}

def factor (f : Hom S (Spec K R)) (m : ∀ z, f.pt z ∈ W) : Hom S (openSpec K W) where
  pt z := ⟨_,m z⟩
  cont := f.cont.subtype_mk _
  map := f.map
  loc := f.loc
  regular := by
    apply regular_of_coords (Fractions.coord (Subtype.val : W → PrimeSpectrum R) K ⊤)
      ((f.pull ⊤).comp (Spec.chart K R).coord) _ _ (fun _ => trivial)
    · exact fun z r => (f.pull_germ z (U := ⊤) trivial ((Spec.chart K R).coord r)).symm
    intro z t
    obtain ⟨a,b,hb,he⟩ := (Spec.chart K R).present ⟨f.pt z,trivial⟩ t
    exact ⟨a,b,((Spec.chart K R).unit _ _).mpr hb,he⟩

theorem sub_factor (f : Hom S (Spec K R)) (m : ∀ z, f.pt z ∈ W) :
    (sub K W).comp (factor f m) = f := by
  apply Hom.ext rfl
  exact fun _ _ _ _ _ => rfl

theorem lift_unique (f : Hom S (Spec K R)) (m : ∀ z, f.pt z ∈ W) :
    ∃! l : Hom S (openSpec K W), (sub K W).comp l = f :=
  ⟨factor f m, sub_factor f m, fun _ h => (sub_open K W).mono (h.trans (sub_factor f m).symm)⟩

#print axioms LRS.Hom.IsOpenImmersion.mono
#print axioms sub_open
#print axioms lift_unique

end openSpec
end
end TargetBridge
