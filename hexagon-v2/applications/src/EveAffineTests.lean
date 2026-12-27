import EveAffineEquivariance

/-!
Direct interfaces for clients using the original algebra-valued Test and
the product Test × G.Point. Only naturality along algebra maps is needed.
-/
namespace TargetBridge
open TopologicalSpace LRS CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K Y Z : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : LRS K Y} {L : LRS K Z} {R A : Type} [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {U : Set R} {G : AffineGroup K A}

theorem HasCharts.fromAlgebras (hL : HasCharts L)
    (F : ∀ (S : Type) [CommRing S] [Algebra K S], Hom (Spec K S) L → Hom (Spec K S) P)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (t : Hom (Spec K S) L) (v : S →ₐ[K] T),
        F T (t.comp (Spec.map v)) = (F S t).comp (Spec.map v)) :
    ∃! h : Hom L P, ∀ {S : Type} [CommRing S] [Algebra K S] (t : Hom (Spec K S) L),
      h.comp t = F S t := by
  let a : AffineTests L P := {
    app := fun {S} _ _ t => F S t
    natural := by
      intro S T _ _ _ _ t v
      obtain ⟨u,rfl⟩ := Spec.map_bijective.2 v
      exact hn t u }
  exact a.realize hL

/-- Realize a natural assignment on the original algebraic test subtype. -/
theorem openSpec.fromTests
    (F : ∀ (S : Type) [CommRing S] [Algebra K S], Test K U S → Hom (Spec K S) P)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Test K U S) (v : S →ₐ[K] T),
        F T (push v p) = (F S p).comp (Spec.map v)) :
    ∃! h : Hom (openSpec K (zariski U)) P,
      ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K U S), h.comp (asMap p) = F S p := by
  let e (S : Type) [CommRing S] [Algebra K S] :
      Test K U S ≃ Hom (Spec K S) (openSpec K (zariski U)) :=
    Equiv.ofBijective asMap asMap_bijective
  let H (S : Type) [CommRing S] [Algebra K S]
      (t : Hom (Spec K S) (openSpec K (zariski U))) := F S ((e S).symm t)
  have app {S : Type} [CommRing S] [Algebra K S] (p : Test K U S) :
      H S (asMap p) = F S p := congrArg (F S) ((e S).symm_apply_apply p)
  have nat {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (t : Hom (Spec K S) (openSpec K (zariski U))) (v : S →ₐ[K] T) :
      H T (t.comp (Spec.map v)) = (H S t).comp (Spec.map v) := by
    obtain ⟨p,rfl⟩ := asMap_bijective.2 t
    rw [asMap_push,app,app,hn]
  obtain ⟨h,hh,unique⟩ := (openSpec.hasCharts K (zariski U)).fromAlgebras H nat
  refine ⟨h,fun p => (hh (asMap p)).trans (app p),?_⟩
  intro k hk
  apply unique
  intro S _ _ t
  obtain ⟨p,rfl⟩ := asMap_bijective.2 t
  exact (hk p).trans (app p).symm

/-- Natural pair data give a unique actual map out of the tensor open. -/
theorem OpenProduct.fromPairs
    (F : ∀ (S : Type) [CommRing S] [Algebra K S],
      Test K U S → G.Point S → Hom (Spec K S) P)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : Test K U S) (g : G.Point S) (v : S →ₐ[K] T),
        F T (push v p) (Point.extend v g) = (F S p g).comp (Spec.map v)) :
    ∃! h : Hom (openSpec K (zariski (overGroup G U))) P,
      ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K U S) (g : G.Point S),
        h.comp (asMap (pack p g)) = F S p g := by
  let H (S : Type) [CommRing S] [Algebra K S] (q : Test K (overGroup G U) S) :=
    F S (QuotAtlas.first q) (second q)
  have nat {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (q : Test K (overGroup G U) S) (v : S →ₐ[K] T) :
      H T (push v q) = (H S q).comp (Spec.map v) :=
    hn (QuotAtlas.first q) (second q) v
  obtain ⟨h,hh,unique⟩ := openSpec.fromTests H nat
  refine ⟨h,?_,?_⟩
  · intro S _ _ p g
    rw [hh]
    unfold H
    rw [first_pack,second_pack]
  intro k hk
  apply unique
  intro S _ _ q
  exact (congrArg (fun u => Hom.comp k (asMap u)) (pack_parts q).symm).trans
    (hk (QuotAtlas.first q) (second q))

#print axioms HasCharts.fromAlgebras
#print axioms openSpec.fromTests
#print axioms OpenProduct.fromPairs

end
end TargetBridge
