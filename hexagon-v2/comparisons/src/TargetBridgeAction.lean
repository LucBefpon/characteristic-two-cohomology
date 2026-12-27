import TargetBridgeMoves
import TargetBridgePullback
import QuotAtlasProduct

/-! Discharge the two product-chart inputs of QuotAtlas. The point
calculation is valid for every prime. All morphisms and sections are
computed from the one action on the given global product. -/
namespace TargetBridge.Generic
open TopologicalSpace PrimeSpectrum LRS CharTwo Char2Atlas QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {U : Set R} {X : G.AlgebraAction R}
    [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] (g : Generic P) (h : LocallyFT P)
    (b : Binary P (Spec K A) M) (a : Hom M P) {i : Hom (openSpec K (zariski U)) P}

def onProduct (t : Y) : Hom (Spec K (g.T h t ⊗[K] A)) P :=
  a.comp (b.rectangle (g.chart h t) (Spec.chart K A))

theorem product_pull (t : Y) [IsDomain (g.T h t ⊗[K] A)] :
    g.sheaf.HasPullback (Product.source (g.T h t) A) (g.onProduct h b a t).pt :=
  (g.onProduct h b a t).hasPullback (FractionRing (g.T h t ⊗[K] A)) g

theorem over_at (t : Y) (p : PrimeSpectrum (g.T h t)) (v : G.Point K) :
    (g.onProduct h b a t).pt (Product.over p v) = atGroup b a v (((g.cover h).charts t).pt p) := by
  rw [g.chart_point]
  exact atGroup_chart b a (g.chart h t) p v

variable {b a}

theorem over_image (hi : i.IsOpenImmersion) (he : Equivariant X b a i)
    (t : Y) (p : PrimeSpectrum (g.T h t)) (m : ((g.cover h).charts t).pt p ∈ hi.image)
    (v : G.Point K) :
    ∃ n : (g.onProduct h b a t).pt (Product.over p v) ∈ hi.image,
      primeAt hi.param.symm ⟨_,n⟩ = comap (X.act v).toRingHom (primeAt hi.param.symm ⟨_,m⟩) := by
  rw [g.over_at]
  exact he.on_image hi m v

theorem onClosed (hi : i.IsOpenImmersion) (he : Equivariant X b a i) (t : Y) :
    OnClosed X (g.cover h) hi.param.symm t (g.onProduct h b a t).pt :=
  fun p _ m v => g.over_image h hi he t p m v

theorem move_eq {move : G.Point K → Y → Y}
    (hm : ∀ t p v, (g.onProduct h b a t).pt (Product.over p v) =
      move v (((g.cover h).charts t).pt p)) (v : G.Point K) (y : Y) :
    atGroup b a v y = move v y := by
  obtain ⟨t,p,hp⟩ := (g.cover h).cover y
  exact hp ▸ (g.over_at h b a t p v).symm.trans (hm t p v)

#print axioms onProduct
#print axioms product_pull
#print axioms over_at
#print axioms over_image
#print axioms onClosed
#print axioms move_eq

end
end TargetBridge.Generic
