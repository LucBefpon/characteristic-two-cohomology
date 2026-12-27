import CharTwo.SymbolTower
import CharTwo.SymbolScalars

/-!
# The actual finite pieces of the Tate ring

A fixed representative at one stage defines a class in the global
ring quotient. Local detection makes this map injective and therefore
identifies the computed Tate rank with the rank inside the ring.
-/
namespace CharTwo.Symbol.Stage
open Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup R] [Module K R]
  {s : A →ₐ[K] A} (P : Stage s.toLinearMap)

def representative : fixed P.act →ₗ[K] fixedRing s.toRingHom where
  toFun x := ⟨x.val.val,congrArg (fun a : P.space => a.val) (fixed_eq x)⟩
  map_add' _ _ := rfl
  map_smul' c x := by
    apply Subtype.ext
    change c • x.val.val = algebraMap K A c * x.val.val
    exact Algebra.smul_def _ _

def representativeMap : fixed P.act →ₗ[K] Tate s.toRingHom :=
  ((clsAlg K s.toRingHom).toLinearMap.comp P.representative)

theorem representative_zero : boundaries P.act ≤ P.representativeMap.ker := by
  intro x hx
  change ∃ a, a + P.act a = x.val at hx
  obtain ⟨a,ha⟩ := hx
  change Symbol.cls _ (P.representative x) = 0
  apply (cls_eq_zero_iff (P.representative x)).mpr
  exact ⟨a.val,congrArg (fun b : P.space => b.val) ha⟩

def extendLinear {V : Type} [AddCommGroup V] [Module K V] (u : V →ₗ[K] V)
    (f : fixed u →ₗ[K] R) (h : boundaries u ≤ f.ker) :
    H u →ₗ[K] R := (boundaries u).liftQ f h

def stageMap : H P.act →ₗ[K] Tate s.toRingHom :=
  extendLinear P.act (R := Tate s.toRingHom) P.representativeMap P.representative_zero

theorem stageMap_cls (x : fixed P.act) :
    P.stageMap (Frontier.Tate.cls P.act x) = Symbol.cls s.toRingHom (P.representative x) := rfl

theorem stageMap_injective (e : A →ₗ[K] R) (kill : ∀ x, e (x+s x) = 0) (det : P.Detect e) :
    Function.Injective P.stageMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨x,rfl⟩ := Frontier.Tate.cls_surjective _ z
  intro h
  rw [stageMap_cls, cls_eq_zero_iff] at h
  obtain ⟨a,ha⟩ := h
  have he : e x.val.val = 0 := (congrArg e ha).symm.trans (kill a)
  obtain ⟨b,hb,hb'⟩ := (P.mem_norms _).mp
    (det _ x.val.property (congrArg (fun y : P.space => y.val) (fixed_eq x)) he)
  exact (cls_zero _ x).mpr ⟨⟨b,hb⟩,Subtype.ext hb'⟩

def image : Submodule K (Tate s.toRingHom) := P.stageMap.range

theorem mem_image (x : Tate s.toRingHom) :
    x ∈ P.image ↔ ∃ y : fixedRing s.toRingHom, y.val ∈ P.space ∧ Symbol.cls _ y = x := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := Frontier.Tate.cls_surjective _ z
    exact ⟨P.representative y,y.val.property,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    let z : fixed P.act := ⟨⟨y.val,hy⟩,Subtype.ext y.property⟩
    exact ⟨Frontier.Tate.cls _ z,rfl⟩

theorem image_mono (Q : Stage s.toLinearMap) (h : P.space ≤ Q.space) : P.image ≤ Q.image := by
  intro x hx
  obtain ⟨a,ha,hax⟩ := (P.mem_image x).mp hx
  exact (Q.mem_image _).mpr ⟨a,h ha,hax⟩

theorem image_size (e : A →ₗ[K] R) (kill : ∀ x, e (x+s x) = 0) (det : P.Detect e)
    [Module.Finite K (H P.act)] :
    Module.Finite K P.image ∧ Module.finrank K P.image = Module.finrank K (H P.act) :=
  ⟨inferInstanceAs (Module.Finite K P.stageMap.range),
    LinearMap.finrank_range_of_inj (P.stageMap_injective e kill det)⟩

end
end CharTwo.Symbol.Stage
