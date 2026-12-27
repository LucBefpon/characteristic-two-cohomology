import TargetBridgeOpenProduct

/-! Equivariance is one commuting square of locally ringed maps on the
given open times G. The arrow into the product has its two projections
specified. No chart of the target occurs in this square. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R A S Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {U : Set R} {X : G.AlgebraAction R}

namespace OpenProduct

def action (X : G.AlgebraAction R)
    (h : comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U)) :
    Hom (openSpec K (zariski (overGroup G U))) (openSpec K (zariski U)) :=
  openMap X.ρ (fun q => show q.val ∈ comap X.ρ.toRingHom ⁻¹' locus U from
    h.symm ▸ (show q.val ∈ locus (overGroup G U) from q.property))

theorem action_test (h : comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U))
    (p : Test K U S) (g : G.Point S) :
    ∃ q : Test K U S, q.val = X.point p.val g ∧
      (action X h).comp (asMap (pack p g)) = asMap q := by
  have hc : Covers (X.point p.val g) U := by
    apply (covers_iff _ _).mpr
    intro r
    change comap (pack p g).val.toRingHom r ∈ comap X.ρ.toRingHom ⁻¹' locus U
    rw [h]
    exact (covers_iff _ _).mp (pack p g).property r
  exact ⟨⟨_,hc⟩,rfl,openMap_test _ _ (pack p g) ⟨_,hc⟩ rfl⟩

end OpenProduct

variable [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}

def Equivariant (X : G.AlgebraAction R) (b : Binary P (Spec K A) M)
    (a : Hom M P) (i : Hom (openSpec K (zariski U)) P) : Prop :=
  ∃ (h : comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U))
    (k : Hom (openSpec K (zariski (overGroup G U))) M),
    b.fst.comp k = i.comp (OpenProduct.fst G U) ∧
    b.snd.comp k = OpenProduct.snd G U ∧
    a.comp k = i.comp (OpenProduct.action X h)

variable {b : Binary P (Spec K A) M} {a : Hom M P} {i : Hom (openSpec K (zariski U)) P}

theorem Equivariant.tests (he : Equivariant X b a i) (p : Test K U S) (g : G.Point S) :
    ∃ q : Test K U S, q.val = X.point p.val g ∧
      a.comp (b.pair (i.comp (asMap p)) (Spec.map g.eval)) = i.comp (asMap q) := by
  obtain ⟨h,k,l,r,e⟩ := he
  obtain ⟨q,hq,eq⟩ := OpenProduct.action_test h p g
  let t := asMap (pack p g)
  have ek : k.comp t = b.pair (i.comp (asMap p)) (Spec.map g.eval) := by
    apply b.ext
    · exact (congrArg (fun u => Hom.comp u t) l).trans
        ((congrArg (Hom.comp i) (OpenProduct.fst_pack p g)).trans (b.left _ _).symm)
    · exact (congrArg (fun u => Hom.comp u t) r).trans
        ((OpenProduct.snd_pack p g).trans (b.right _ _).symm)
  refine ⟨q,hq,?_⟩
  rw [←ek]
  exact (congrArg (fun u => Hom.comp u t) e).trans (congrArg (Hom.comp i) eq)

#print axioms OpenProduct.action_test
#print axioms Equivariant.tests

end
end TargetBridge
