import CharTwo.VertexClosedImmersion

/-!
# Closed subgroup functors and their representing morphisms

A natural family of group homomorphisms comes from a unique morphism.
For a represented subgroup, the image being cut out by equations over
all algebras is exactly surjectivity of the coordinate map. We also
identify the reduced subgroup with the hull of its rational points via
mutually inverse scheme homomorphisms.
-/
namespace CharTwo.AffineGroup.Hom
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {D : AffineGroup K B} {E : AffineGroup K C}

theorem generic_ext {f g : D.Hom G} (h : f.point D.generic = g.point D.generic) : f = g := by
  have p : f.pull = g.pull := congrArg Point.eval h
  cases f
  cases g
  cases p
  rfl

theorem represent_natural
    (F : ∀ (S : Type) [CommRing S] [Algebra K S], D.Point S →* G.Point S)
    (hn : ∀ (S T : Type) [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (p : S →ₐ[K] T) (x : D.Point S), Point.extend p (F S x) = F T (Point.extend p x)) :
    ∃! f : D.Hom G, ∀ (S : Type) [CommRing S] [Algebra K S] (x : D.Point S),
      f.point x = F S x := by
  let p := (F B D.generic).eval
  have e (S : Type) [CommRing S] [Algebra K S] (x : D.Point S) :
      (⟨x.eval.comp p⟩ : G.Point S) = F S x := hn B S x.eval D.generic
  let f : D.Hom G := {
    pull := p
    product := by
      intro S _ _ x y
      rw [e,e,e,map_mul] }
  refine ⟨f,e,fun g hg => generic_ext ?_⟩
  exact hg B D.generic

theorem closedImmersion_iff_equations (f : D.Hom G) :
    f.ClosedImmersion ↔
      (∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (f.point (R := S))) ∧
      ∃ I : Ideal A, ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
        g ∈ (f.point (R := S)).range ↔ I ≤ RingHom.ker g.eval.toRingHom := by
  constructor
  · intro h
    exact ⟨fun _ _ _ => h.injective,_,fun _ _ _ => h.points⟩
  rintro ⟨hi,I,he⟩
  let q : G.Point (A ⧸ I) := ⟨Ideal.Quotient.mkₐ K I⟩
  obtain ⟨x,hx⟩ := (he _ q).mpr (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hI : I ≤ RingHom.ker f.pull.toRingHom :=
    (he B (f.point D.generic)).mp ⟨_,rfl⟩
  let p := Ideal.Quotient.liftₐ I f.pull hI
  have e : Point.extend p x = D.generic := by
    apply hi B
    change Point.extend p (f.point x) = _
    rw [hx]
    rfl
  intro b
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x.eval b)
  refine ⟨a,?_⟩
  change p (Ideal.Quotient.mk I a) = b
  rw [ha]
  exact congrArg (fun z : D.Point B => z.eval b) e

namespace ClosedImmersion

theorem cancel {f : D.Hom G} (hf : f.ClosedImmersion) {u v : E.Hom D}
    (h : f.comp u = f.comp v) : u = v :=
  generic_ext (hf.injective (congrArg (fun k : E.Hom G => k.point E.generic) h))

theorem factor {f : D.Hom G} (hf : f.ClosedImmersion) (g : E.Hom G)
    (hg : g.point E.generic ∈ (f.point (R := C)).range) :
    ∃! u : E.Hom D, f.comp u = g := by
  obtain ⟨z,hz⟩ := hg
  have e (S : Type) [CommRing S] [Algebra K S] (x : E.Point S) :
      f.point (⟨x.eval.comp z.eval⟩ : D.Point S) = g.point x :=
    congrArg (Point.extend x.eval) hz
  let u : E.Hom D := {
    pull := z.eval
    product := by
      intro S _ _ x y
      apply hf.injective
      rw [map_mul,e,e,e,map_mul] }
  have hu : f.comp u = g := generic_ext hz
  exact ⟨u,hu,fun _ h => hf.cancel (h.trans hu.symm)⟩

theorem unique_of_range {f : D.Hom G} {g : E.Hom G} (hf : f.ClosedImmersion)
    (hg : g.ClosedImmersion)
    (hr : ∀ (S : Type) [CommRing S] [Algebra K S],
      (f.point (R := S)).range = (g.point (R := S)).range) :
    ∃ (u : D.Hom E) (v : E.Hom D), g.comp u = f ∧ f.comp v = g ∧
      v.comp u = id D ∧ u.comp v = id E := by
  obtain ⟨u,hu,_⟩ := hg.factor f (by rw [←hr];exact ⟨_,rfl⟩)
  obtain ⟨v,hv,_⟩ := hf.factor g (by rw [hr];exact ⟨_,rfl⟩)
  refine ⟨u,v,hu,hv,hf.cancel ?_,hg.cancel ?_⟩
  · change (f.comp v).comp u = f
    rw [hv,hu]
  change (g.comp u).comp v = g
  rw [hu,hv]

theorem isomorphic_hull {f : D.Hom G} (hf : f.ClosedImmersion) (hd : D.separating) :
    let U := (f.point (R := K)).range
    ∃ (u : D.Hom (Hull.scheme U)) (v : (Hull.scheme U).Hom D),
      (Hull.incl U).comp u = f ∧ f.comp v = Hull.incl U ∧
        v.comp u = id D ∧ u.comp v = id (Hull.scheme U) :=
  hf.unique_of_range (g := Hull.incl _) (Hull.onto _) (fun _ _ _ => hf.image_hull hd)

end ClosedImmersion
end
end CharTwo.AffineGroup.Hom
