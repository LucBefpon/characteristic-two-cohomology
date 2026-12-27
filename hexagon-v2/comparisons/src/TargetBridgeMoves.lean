import TargetBridgeEquivariance
import TargetBridgeResidue
import TargetBridgeSpecialization

/-! Compare rational translates at arbitrary points of the open. The
specialized map uses the given action, the product and the residue field. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 710000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {U : Set R} {X : G.AlgebraAction R}

def atGroup (b : Binary P (Spec K A) M) (a : Hom M P) (g : G.Point K) (y : Y) : Y :=
  a.pt ((b.pair (canonicalPoint P y) (Spec.map (base (kappa P y) g).eval)).pt ⊥)

variable {b : Binary P (Spec K A) M} {a : Hom M P} {i : Hom (openSpec K (zariski U)) P}

theorem Equivariant.translate (he : Equivariant X b a i) (hi : i.IsOpenImmersion)
    (x : zariski U) (g : G.Point K) :
    ∃ z : zariski U, atGroup b a g (i.pt x) = i.pt z ∧
      z.val = comap (X.act g).toRingHom x.val := by
  obtain ⟨p,hp,ep⟩ := hi.residueTest x
  obtain ⟨q,hq,eq⟩ := he.tests p (base (kappa P (i.pt x)) g)
  rw [ep] at eq
  refine ⟨(asMap q).pt ⊥,congrArg (fun u => Hom.pt u ⊥) eq,?_⟩
  rw [asMap_pt,hq,←point_comp X p.val g,←hp]
  rfl

theorem Equivariant.on_image (he : Equivariant X b a i) (hi : i.IsOpenImmersion)
    {y : Y} (m : y ∈ hi.image) (g : G.Point K) :
    ∃ n : atGroup b a g y ∈ hi.image,
      (hi.param.symm ⟨_,n⟩).val = comap (X.act g).toRingHom (hi.param.symm ⟨_,m⟩).val := by
  obtain ⟨x,rfl⟩ := m
  obtain ⟨z,ez,hz⟩ := he.translate hi x g
  have e (w : zariski U) (h : i.pt w ∈ hi.image) : hi.param.symm ⟨_,h⟩ = w :=
    hi.param.symm_apply_apply w
  rw [ez]
  refine ⟨⟨z,rfl⟩,?_⟩
  exact (congrArg Subtype.val (e z ⟨z,rfl⟩)).trans
    (hz.trans (congrArg (comap (X.act g).toRingHom) (congrArg Subtype.val (e x ⟨x,rfl⟩)).symm))

theorem atGroup_chart {T : Type} [CommRing T] [Algebra K T] {V : Opens Y}
    (b : Binary P (Spec K A) M) (a : Hom M P) (c : Chart P T V)
    (p : PrimeSpectrum T) (g : G.Point K) :
    (a.comp (b.rectangle c (Spec.chart K A))).pt (comap (specialize T g).toRingHom p) =
      atGroup b a g (c.spec.symm p).val := by
  have h := b.residue_pair c (c.spec.symm p).property g
  rw [show c.spec ⟨_, (c.spec.symm p).property⟩ = p from c.spec.apply_symm_apply p] at h
  exact congrArg a.pt h

#print axioms Equivariant.translate
#print axioms Equivariant.on_image
#print axioms atGroup_chart

end
end TargetBridge
