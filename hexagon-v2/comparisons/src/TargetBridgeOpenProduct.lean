import TargetBridgeTests
import QuotAtlasTensor

/-! The actual open overGroup is the product with G on all affine tests
of locally ringed maps, and its pairing is the quotient's pack. -/
namespace TargetBridge.OpenProduct
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 710000

variable {K R A S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] (G : AffineGroup K A) (U : Set R)

theorem left_mem (q : zariski (overGroup G U)) :
    comap (includeLeft : R →ₐ[K] R ⊗[K] A).toRingHom q.val ∈ zariski U := by
  obtain ⟨_, ⟨r,hr,rfl⟩,h⟩ := (mem_zariski q.val).mp q.property
  exact (mem_zariski _).mpr ⟨r,hr,h⟩

def fst : Hom (openSpec K (zariski (overGroup G U))) (openSpec K (zariski U)) :=
  openMap includeLeft (left_mem G U)

def snd : Hom (openSpec K (zariski (overGroup G U))) (Spec K A) :=
  (Spec.map includeRight).comp (openSpec.sub K _)

variable {G U}

theorem fst_test (p : Test K (overGroup G U) S) :
    (fst G U).comp (asMap p) = asMap (QuotAtlas.first p) :=
  openMap_test _ (left_mem G U) p (QuotAtlas.first p) rfl

theorem snd_test (p : Test K (overGroup G U) S) :
    (snd G U).comp (asMap p) = Spec.map (second p).eval :=
  (congrArg (Hom.comp (Spec.map (includeRight : A →ₐ[K] R ⊗[K] A))) (asMap_sub p)).trans
    ((Spec.chart K A).map_comp includeRight p.val)

theorem fst_pack (p : Test K U S) (g : G.Point S) :
    (fst G U).comp (asMap (pack p g)) = asMap p := by rw [fst_test, first_pack]

theorem snd_pack (p : Test K U S) (g : G.Point S) :
    (snd G U).comp (asMap (pack p g)) = Spec.map g.eval := by rw [snd_test, second_pack]

def product (G : AffineGroup K A) (U : Set R) :
    Binary (openSpec K (zariski U)) (Spec K A) (openSpec K (zariski (overGroup G U))) where
  fst := fst G U
  snd := snd G U
  universal := by
    intro B _ _ f h
    obtain ⟨p,rfl⟩ := asMap_bijective.2 f
    obtain ⟨v,rfl⟩ := Spec.map_bijective.2 h
    let g : G.Point B := ⟨v⟩
    refine ⟨asMap (pack p g),⟨fst_pack p g,snd_pack p g⟩, ?_⟩
    rintro k ⟨l,r⟩
    obtain ⟨q,rfl⟩ := asMap_bijective.2 k
    have he : QuotAtlas.first q = p := asMap_bijective.1 ((fst_test q).symm.trans l)
    have hg : second q = g := AffineGroup.Point.ext
      (Spec.map_bijective.1 ((snd_test q).symm.trans r))
    rw [←he,←hg,pack_parts]

theorem pair_pack (p : Test K U S) (g : G.Point S) :
    (product G U).pair (asMap p) (Spec.map g.eval) = asMap (pack p g) :=
  ((product G U).universal _ _).unique
    ⟨(product G U).left _ _,(product G U).right _ _⟩ ⟨fst_pack p g,snd_pack p g⟩

#print axioms product
#print axioms pair_pack

end
end TargetBridge.OpenProduct
