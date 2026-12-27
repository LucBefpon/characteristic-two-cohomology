import PhaseTwo.CoverUniversalFieldTower
import PhaseTwo.DerivedCoverSchemeKernel

/-!
# Functoriality of the represented group-scheme kernels

A commutative square of arbitrary group homomorphisms gives a unique
restriction to the scheme-theoretic kernels, including nonreduced ones.
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

open _root_.PhaseTwo.DerivedCover.SchemeKernel
variable {D E R : Type} [CommRing D] [Algebra K D] [CommRing E] [Algebra K E]
    [CommRing R] [Algebra K R] {G : AffineGroup K D} {J : AffineGroup K E}
    {W : AffineGroup K R} {a : Y.Hom G} {b : Z.Hom H} {c : W.Hom J}
    {f : G.Hom H} {g : H.Hom J} {u : Y.Hom Z} {v : Z.Hom W}

theorem kernel_factor (h : b.comp u = f.comp a) :
    ∃! k : (equations a).scheme.Hom (equations b).scheme,
      (equations b).incl.comp k = u.comp (equations a).incl := by
  apply (equations b).immersion.factor
  rw [SchemeKernel.range]
  let y := (equations a).incl.point (equations a).scheme.generic
  have hy : a.point y = 1 := (equations a).universal
  change b.point (u.point y) = 1
  have he : b.point (u.point y) = f.point (a.point y) :=
    congrArg (fun j => j.point y) h
  rw [he,hy,map_one]

def kernelMap (h : b.comp u = f.comp a) :
    (equations a).scheme.Hom (equations b).scheme :=
  (kernel_factor h).exists.choose

theorem kernelMap_commute (h : b.comp u = f.comp a) :
    (equations b).incl.comp (kernelMap h) = u.comp (equations a).incl :=
  (kernel_factor h).exists.choose_spec

theorem kernelMap_id (a : Y.Hom G) :
    kernelMap (show a.comp (Hom.id Y) = (Hom.id G).comp a from rfl) =
      Hom.id (equations a).scheme := by
  apply (equations a).immersion.cancel
  rw [kernelMap_commute]
  rfl

theorem kernelMap_comp (hu : b.comp u = f.comp a) (hv : c.comp v = g.comp b)
    (h : c.comp (v.comp u) = (g.comp f).comp a) :
    kernelMap h = (kernelMap hv).comp (kernelMap hu) := by
  apply (equations c).immersion.cancel
  rw [kernelMap_commute]
  change _ = ((equations c).incl.comp (kernelMap hv)).comp (kernelMap hu)
  rw [kernelMap_commute]
  change _ = v.comp ((equations b).incl.comp (kernelMap hu))
  rw [kernelMap_commute]
  rfl

theorem kernelIso {e : Y.Isomorphism Z} {d : G.Isomorphism H}
    (h : b.comp e.hom = d.hom.comp a) :
    ∃! k : (equations a).scheme.Isomorphism (equations b).scheme,
      (equations b).incl.comp k.hom = e.hom.comp (equations a).incl := by
  have hi : a.comp e.inv = d.inv.comp b := by
    calc
      a.comp e.inv = (d.inv.comp d.hom).comp (a.comp e.inv) := by rw [d.left]; rfl
      _ = d.inv.comp ((d.hom.comp a).comp e.inv) := rfl
      _ = d.inv.comp (b.comp (e.hom.comp e.inv)) := by rw [← h]; rfl
      _ = d.inv.comp b := by rw [e.right]; rfl
  have hl : (kernelMap hi).comp (kernelMap h) = Hom.id (equations a).scheme := by
    apply (equations a).immersion.cancel
    change ((equations a).incl.comp (kernelMap hi)).comp (kernelMap h) = _
    rw [kernelMap_commute]
    change e.inv.comp ((equations b).incl.comp (kernelMap h)) = _
    rw [kernelMap_commute]
    change (e.inv.comp e.hom).comp (equations a).incl = _
    rw [e.left]
    rfl
  have hr : (kernelMap h).comp (kernelMap hi) = Hom.id (equations b).scheme := by
    apply (equations b).immersion.cancel
    change ((equations b).incl.comp (kernelMap h)).comp (kernelMap hi) = _
    rw [kernelMap_commute]
    change e.hom.comp ((equations a).incl.comp (kernelMap hi)) = _
    rw [kernelMap_commute]
    change (e.hom.comp e.inv).comp (equations b).incl = _
    rw [e.right]
    rfl
  exact ⟨⟨_,_,hl,hr⟩,kernelMap_commute h,fun _ hk =>
    iso_hom_injective ((equations b).immersion.cancel (hk.trans (kernelMap_commute h).symm))⟩

end PhaseTwo.CoverField
