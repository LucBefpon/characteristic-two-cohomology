import EveAffineCharts
import TargetBridgeChartIso
import TargetBridgeProbe
import TargetBridgeProduct
import TargetBridgeRead

/-!
Compare a natural family on a chart with its value on an arbitrary affine
test at a prime. The probe belongs to the *test source*. Its closed point
detects the necessary germ equality without assuming a reduced test ring.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS IsLocalRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K Z Y D E : Type} [Field K] [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E]

/-- A family on affine sources, natural under affine precomposition. -/
structure AffineTests (L : LRS K Z) (P : LRS K Y) where
  app : ∀ {S : Type} [CommRing S] [Algebra K S], Hom (Spec K S) L → Hom (Spec K S) P
  natural : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (t : Hom (Spec K S) L) (v : Hom (Spec K T) (Spec K S)),
    app (t.comp v) = (app t).comp v

variable {L : LRS K Z} {P : LRS K Y} {Q : LRS K D} {N : LRS K E}
    {B S : Type} [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]

namespace AffineTests

/-- Express the agreement with a candidate local section by an equality
in the common source stalk. This form avoids transporting stalk elements
between two differently named points. -/
def Match {U : Opens Z} {V : Opens Y} (f : Hom Q L) (g : Hom Q P)
    (d : D) (s : L.obj U) (w : P.obj V) : Prop :=
  ∀ (m : f.pt d ∈ U) (n : g.pt d ∈ V), f.map d (L.germ m s) = g.map d (P.germ n w)

variable {f : Hom Q L} {g : Hom Q P} {U : Opens Z} {V : Opens Y}
    {s : L.obj U} {w : P.obj V}

theorem Match.comp (v : Hom N Q) (e : E) (h : Match f g (v.pt e) s w) :
    Match (f.comp v) (g.comp v) e s w :=
  fun m n => congrArg (v.map e) (h m n)

theorem Match.of_comp (v : Hom N Q) (e : E) (hv : Function.Injective (v.map e))
    (h : Match (f.comp v) (g.comp v) e s w) : Match f g (v.pt e) s w :=
  fun m n => hv (h m n)

variable (F : AffineTests L P)

/-- At any common image point, agreement on chart germs implies agreement
on the test. Only the chart is required to be an open immersion. -/
theorem compare {W : Opens Z} (c : Chart L B W) (p : PrimeSpectrum B)
    (t : Hom (Spec K S) L) (q : PrimeSpectrum S)
    (e : t.pt q = (c.fromSpec (AlgHom.id K B)).pt p) :
    let u := c.fromSpec (AlgHom.id K B)
    (F.app t).pt q = (F.app u).pt p ∧
    ∀ {I : Opens Z} {J : Opens Y} (s : L.obj I) (w : P.obj J),
      Match u (F.app u) p s w → Match t (F.app t) q s w := by
  let u := c.fromSpec (AlgHom.id K B)
  let a := Spec.chart K S
  let x : (⊤ : Opens (PrimeSpectrum S)) := ⟨q,trivial⟩
  let v := a.probe x
  let r := closedPoint ((Spec K S).stalk q)
  have vr : v.pt r = q := a.probe_point x
  have tr : (t.comp v).pt r = u.pt p := (congrArg t.pt vr).trans e
  have mem : (t.comp v).pt r ∈ W := tr.symm ▸ c.from_mem _ p
  have lands (z) : (t.comp v).pt z ∈ W :=
    ((specializes_closedPoint z).map (t.comp v).cont).mem_open W.isOpen mem
  let l := Spec.map (c.read (t.comp v) lands)
  have fac : u.comp l = t.comp v := by
    exact (c.map_comp _ _).trans (c.fromSpec_read _ lands)
  have lr : l.pt r = p := c.immersion.emb.injective
    ((congrArg (fun k => Hom.pt k r) fac).trans tr)
  have nat : (F.app u).comp l = (F.app t).comp v :=
    (F.natural u l).symm.trans ((congrArg F.app fac).trans (F.natural t v))
  constructor
  · exact (congrArg (F.app t).pt vr.symm).trans
      ((congrArg (fun k => Hom.pt k r) nat.symm).trans (congrArg (F.app u).pt lr))
  intro I J b d h
  have onChart : Match u (F.app u) (l.pt r) b d := lr.symm ▸ h
  have onProbe := Match.comp l r onChart
  rw [fac,nat] at onProbe
  have atPrime := Match.of_comp v r (a.probe_injective x) onProbe
  exact vr ▸ atPrime

/-- At x choose the inverse of one chart stalk map. The comparison above
checks its effect on every test and thus on all the other charts at x. -/
theorem value (hL : HasCharts L) (x : Z) :
    ∃ (y : Y) (a : P.stalk y →ₐ[K] L.stalk x), IsLocalHom a ∧
      ∀ {T : Type} [CommRing T] [Algebra K T] (t : Hom (Spec K T) L) (q : PrimeSpectrum T),
        t.pt q = x → (F.app t).pt q = y ∧
          ∀ {I : Opens Z} {J : Opens Y} (m : x ∈ I) (n : y ∈ J) (b : L.obj I) (d : P.obj J),
            L.germ m b = a (P.germ n d) → Match t (F.app t) q b d := by
  obtain ⟨B,_,_,W,hx,⟨c⟩⟩ := hL x
  obtain ⟨p,rfl⟩ := (show x ∈ c.immersion.image from c.image_open.ge hx)
  let u := c.fromSpec (AlgHom.id K B)
  let v := F.app u
  let j := AlgEquiv.ofBijective (u.map p) (c.immersion.iso p)
  let a := j.symm.toAlgHom.comp (v.map p)
  have ha (d) : u.map p (a d) = v.map p d := j.apply_symm_apply _
  refine ⟨v.pt p,a,⟨fun d hd => (v.loc p).map_nonunit d ?_⟩,?_⟩
  · exact (ha d) ▸ hd.map (u.map p)
  intro T _ _ t q eq
  obtain ⟨he,hm⟩ := F.compare c p t q eq
  refine ⟨he,?_⟩
  intro I J m n b d hd
  apply hm
  intro _ _
  exact (congrArg (u.map p) hd).trans (ha _)

/-- A single point function and family of local algebra maps, with their
two compatibility equations for *all* affine tests. -/
theorem stalk_data (hL : HasCharts L) :
    ∃ (f : Z → Y) (a : ∀ x, P.stalk (f x) →ₐ[K] L.stalk x), (∀ x, IsLocalHom (a x)) ∧
      ∀ {T : Type} [CommRing T] [Algebra K T] (t : Hom (Spec K T) L) (q : PrimeSpectrum T),
        (F.app t).pt q = f (t.pt q) ∧
          ∀ (J : Opens Y) (m : f (t.pt q) ∈ J) (n : (F.app t).pt q ∈ J) (d : P.obj J),
            t.map q (a (t.pt q) (P.germ m d)) = (F.app t).map q (P.germ n d) := by
  choose f a ha using F.value hL
  refine ⟨f,a,fun x => (ha x).1,?_⟩
  intro T _ _ t q
  obtain ⟨he,hm⟩ := (ha (t.pt q)).2 t q rfl
  refine ⟨he,?_⟩
  intro J m n d
  obtain ⟨I,i,b,hb⟩ := L.rep (t.pt q) (a (t.pt q) (P.germ m d))
  exact (congrArg (t.map q) hb.symm).trans (hm i m b d hb i n)

#print axioms compare
#print axioms value
#print axioms stalk_data

end AffineTests
end
end TargetBridge
