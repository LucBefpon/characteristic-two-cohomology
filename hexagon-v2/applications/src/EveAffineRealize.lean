import EveAffineProbe

/-!
A natural family on affine tests with locally affine source is represented by
a unique morphism in the released LRS model. The receiving space is arbitrary.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K Z Y : Type} [Field K] [TopologicalSpace Z] [TopologicalSpace Y]
    {L : LRS K Z} {P : LRS K Y}

/-- Affine tests detect equality of maps out of a charted source, including
the maps on stalks. -/
theorem HasCharts.hom_ext (hL : HasCharts L) {f g : Hom L P}
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (t : Hom (Spec K S) L),
      f.comp t = g.comp t) : f = g := by
  apply Hom.ext
  · funext x
    obtain ⟨B,_,_,U,m,⟨c⟩⟩ := hL x
    obtain ⟨p,rfl⟩ := (show x ∈ c.immersion.image from c.image_open.ge m)
    exact congrArg (fun v => Hom.pt v p) (h (c.fromSpec (AlgHom.id K B)))
  intro x V hf hg s
  obtain ⟨B,_,_,U,m,⟨c⟩⟩ := hL x
  obtain ⟨p,rfl⟩ := (show x ∈ c.immersion.image from c.image_open.ge m)
  apply (c.immersion.iso p).1
  exact Hom.of_eq (U := V) (h (c.fromSpec (AlgHom.id K B))) p hf hg s

/-- Continuity can be checked on the source charts, which are open maps. -/
theorem HasCharts.continuous (hL : HasCharts L) {f : Z → Y}
    (hf : ∀ {S : Type} [CommRing S] [Algebra K S] (t : Hom (Spec K S) L),
      Continuous (f ∘ t.pt)) : Continuous f := by
  apply continuous_def.mpr
  intro V hV
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨B,_,_,U,m,⟨c⟩⟩ := hL x
  obtain ⟨p,rfl⟩ := (show x ∈ c.immersion.image from c.image_open.ge m)
  let u := c.fromSpec (AlgHom.id K B)
  let W := (f ∘ u.pt) ⁻¹' V
  refine ⟨u.pt '' W,?_,c.immersion.emb.isOpenMap _ (hV.preimage (hf u)),⟨p,hx,rfl⟩⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hq

namespace AffineTests
variable (F : AffineTests L P)

/-- On the intersection of a chart with the inverse image, pull the
section back along the test value and transport it by the chart. The stalk
equations identify its germs everywhere on this neighborhood. -/
theorem regular (hL : HasCharts L)
    (f : Z → Y) (hf : Continuous f) (a : ∀ x, P.stalk (f x) →ₐ[K] L.stalk x)
    (he : ∀ {S : Type} [CommRing S] [Algebra K S] (t : Hom (Spec K S) L) (q : PrimeSpectrum S),
      (F.app t).pt q = f (t.pt q) ∧
        ∀ (J : Opens Y) (m : f (t.pt q) ∈ J) (n : (F.app t).pt q ∈ J) (d : P.obj J),
          t.map q (a (t.pt q) (P.germ m d)) = (F.app t).map q (P.germ n d))
    (V : Opens Y) (s : P.obj V) :
    ∃ b : L.obj (preimage hf V), ∀ x : Z, ∀ m : f x ∈ V,
      L.germ (U := preimage hf V) (y := x) m b = a x (P.germ m s) := by
  let D := preimage hf V
  apply L.realize (U := D) (fun x => a x.val (P.germ (U := V) (y := f x.val) x.property s))
  rintro ⟨x,hx⟩
  obtain ⟨B,_,_,U,m,⟨c⟩⟩ := hL x
  obtain ⟨p,rfl⟩ := (show x ∈ c.immersion.image from c.image_open.ge m)
  let u := c.fromSpec (AlgHom.id K B)
  let g := F.app u
  let W := c.immersion.image ⊓ D
  have j : preimage u.cont W ≤ preimage g.cont V := by
    intro q hq
    change (F.app u).pt q ∈ V
    rw [(he u q).1]
    exact hq.2
  let r := (Spec K B).res j (g.pull V s)
  obtain ⟨b,hb⟩ := (c.immersion.interior (V := W) inf_le_left).2 r
  refine ⟨W,⟨⟨p,rfl⟩,hx⟩,inf_le_right,b,?_⟩
  intro y hy
  obtain ⟨q,rfl⟩ := (show y ∈ c.immersion.image from hy.1)
  have hq : q ∈ preimage u.cont W := hy
  apply (c.immersion.iso q).1
  exact (u.pull_germ q hy b).symm.trans
    ((congrArg ((Spec K B).germ hq) hb).trans
      (((Spec K B).germ_res j hq (g.pull V s)).trans
        ((g.pull_germ q (j hq) s).trans ((he u q).2 V hy.2 (j hq) s).symm)))

/-- Realization, including the empty source and arbitrary nonreduced tests. -/
theorem realize (hL : HasCharts L) :
    ∃! h : Hom L P, ∀ {S : Type} [CommRing S] [Algebra K S] (t : Hom (Spec K S) L),
      h.comp t = F.app t := by
  obtain ⟨f,a,hl,he⟩ := F.stalk_data hL
  have hf : Continuous f := by
    apply hL.continuous
    intro S _ _ t
    have e : (F.app t).pt = f ∘ t.pt := funext fun q => (he t q).1
    exact e ▸ (F.app t).cont
  let h : Hom L P := ⟨f,hf,a,hl,F.regular hL f hf a he⟩
  have test {S : Type} [CommRing S] [Algebra K S] (t : Hom (Spec K S) L) :
      h.comp t = F.app t := by
    apply Hom.ext (funext fun q => (he t q).1.symm)
    exact fun q => (he t q).2
  refine ⟨h,fun t => test t,?_⟩
  intro k hk
  exact hL.hom_ext fun t => (hk t).trans (test t).symm

end AffineTests

/-- The unbundled statement for any open in any affine spectrum. -/
theorem openSpec.fromAffines {R : Type} [CommRing R] [Algebra K R] (W : Opens (PrimeSpectrum R))
    (F : ∀ (S : Type) [CommRing S] [Algebra K S],
      Hom (Spec K S) (openSpec K W) → Hom (Spec K S) P)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (t : Hom (Spec K S) (openSpec K W)) (v : Hom (Spec K T) (Spec K S)),
        F T (t.comp v) = (F S t).comp v) :
    ∃! h : Hom (openSpec K W) P, ∀ {S : Type} [CommRing S] [Algebra K S]
      (t : Hom (Spec K S) (openSpec K W)), h.comp t = F S t := by
  let A : AffineTests (openSpec K W) P := ⟨fun {S} _ _ t => F S t,hn⟩
  exact A.realize (openSpec.hasCharts K W)

#print axioms HasCharts.hom_ext
#print axioms HasCharts.continuous
#print axioms AffineTests.regular
#print axioms AffineTests.realize
#print axioms openSpec.fromAffines

end
end TargetBridge
