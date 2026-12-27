import PhaseTwo.UpperFieldPair

/-! # Geometric torus times contracting subgroup, on all algebras -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {E : Subgroup (G.Point K)} (p : Decomposes f v E)

include p in
theorem Decomposes.transfer {P Q : Type} [CommRing P] [Algebra K P]
    [CommRing Q] [Algebra K Q] {X : AffineGroup K P} {Y : AffineGroup K Q}
    {a : X.Hom G} {b : Y.Hom G} (ha : a.ClosedImmersion) (hb : b.ClosedImmersion)
    (h : ∀ (S : Type) [CommRing S] [Algebra K S],
      (a.point (R := S)).range = (f.point (R := S)).range)
    (k : ∀ (S : Type) [CommRing S] [Algebra K S],
      (b.point (R := S)).range = (v.point (R := S)).range) :
    Decomposes a b E where
  unique S _ _ x y u w e := by
    obtain ⟨x',hx⟩ := (h S).le (show a.point x ∈ (a.point (R := S)).range from ⟨x,rfl⟩)
    obtain ⟨y',hy⟩ := (h S).le (show a.point y ∈ (a.point (R := S)).range from ⟨y,rfl⟩)
    obtain ⟨u',hu⟩ := (k S).le (show b.point u ∈ (b.point (R := S)).range from ⟨u,rfl⟩)
    obtain ⟨w',hw⟩ := (k S).le (show b.point w ∈ (b.point (R := S)).range from ⟨w,rfl⟩)
    rw [← hx,← hy,← hu,← hw] at e
    obtain ⟨rfl,rfl⟩ := p.unique S x' y' u' w' e
    exact ⟨ha.injective (hx.symm.trans hy),hb.injective (hu.symm.trans hw)⟩
  image S _ _ g := by
    rw [p.image S]
    constructor
    · rintro ⟨x,u,rfl⟩
      obtain ⟨y,hy⟩ := (h S).ge (show f.point x ∈ (f.point (R := S)).range from ⟨x,rfl⟩)
      obtain ⟨w,hw⟩ := (k S).ge (show v.point u ∈ (v.point (R := S)).range from ⟨u,rfl⟩)
      exact ⟨y,w,by rw [hy,hw]⟩
    rintro ⟨x,u,rfl⟩
    obtain ⟨y,hy⟩ := (h S).le (show a.point x ∈ (a.point (R := S)).range from ⟨x,rfl⟩)
    obtain ⟨w,hw⟩ := (k S).le (show b.point u ∈ (b.point (R := S)).range from ⟨u,rfl⟩)
    exact ⟨y,w,by rw [hy,hw]⟩

theorem half_decomposition [IsAlgClosed K] [Algebra.FiniteType K A]
    {r : ℕ} (T : G.Torus r) (η : Lattice r) :
    Decomposes (Hull.incl T.τ.range) (Hull.incl (T.rising η)) (T.half η) where
  unique S _ _ x y u w e := by
    let h : T.half η = T.half η := rfl
    have he := (Torus.schemeProjection_split (S := S) h).injective
      (a₁ := (x,u)) (a₂ := (y,w)) (Hull.point_inj (T.half η) (by rw [map_mul,map_mul]; exact e))
    exact Prod.mk.inj he
  image S _ _ g := by
    let h : T.half η = T.half η := rfl
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨⟨x,u⟩,e⟩ := (Torus.schemeProjection_split (S := S) h).surjective z
      refine ⟨x,u,?_⟩
      rw [← e,map_mul]
      rfl
    rintro ⟨x,u,rfl⟩
    exact ⟨(Torus.torusInto h).point x * (Torus.risingInto h).point u,by rw [map_mul]; rfl⟩

end PhaseTwo.UpperField
