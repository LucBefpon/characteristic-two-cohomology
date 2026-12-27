import PhaseTwo.RepDChange
import PhaseTwo.RepDCompose

/-!
A quotient by a separated orbit relation on commutative test algebras.
A representative may exist only after a faithfully flat finitely presented
extension. Equality is tested after arbitrary common refinements.
-/
noncomputable section
namespace IndB
open CharTwo.OrbitOpen
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K R S T U V : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]

abbrev Cover (i : R →ₐ[K] S) := Fppf i.toRingHom

theorem cover_id (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    Cover (AlgHom.id K R) :=
  ⟨faithfullyFlat_algebraMap.mpr (show Faithful R R from
    ⟨flat_of_free,pure_of_split .id rfl⟩),RingHom.FinitePresentation.id R⟩

theorem cover_comp {i : R →ₐ[K] S} {j : S →ₐ[K] T} (hj : Cover j) (hi : Cover i) :
    Cover (j.comp i) :=
  ⟨PhaseTwo.Rep.faithful_comp _ _ hi.ff hj.ff,hj.presentation.comp hi.presentation⟩

/-- Descent of a coordinate, with compatibility quantified on all overlaps. -/
theorem scalar_descend {i : R →ₐ[K] S} (hi : Cover i) (x : S)
    (hx : ∀ {U : Type} [CommRing U] [Algebra K U] (u v : S →ₐ[K] U),
      u.comp i = v.comp i → u x = v x) : ∃! a : R, i a = x := by
  let := i.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  open scoped TensorProduct in
    let W := S ⊗[R] S
    let u : S →ₐ[K] W :=
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := S)).restrictScalars K
    let v : S →ₐ[K] W :=
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).restrictScalars K
    have huv : u.comp i = v.comp i := (cartesian_of_tensor i i).square
    obtain ⟨a,ha⟩ := (show Faithful R S from hi.ff).pure.equalizer x (hx u v huv)
    exact ⟨a,ha,fun _ h => hi.injective (h.trans ha.symm)⟩

/-- A functor on affine tests with an equivalence relation whose truth
descends. No hypothesis that the presheaf of orbits is a sheaf. -/
structure Presentation (K : Type) [Field K] where
  Obj : ∀ (R : Type) [CommRing R] [Algebra K R], Type
  map : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S],
    (R →ₐ[K] S) → Obj R → Obj S
  map_id : ∀ {R : Type} [CommRing R] [Algebra K R] (x : Obj R), map (AlgHom.id K R) x = x
  map_comp : ∀ {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing T] [Algebra K T] (g : S →ₐ[K] T) (f : R →ₐ[K] S) (x : Obj R),
    map g (map f x) = map (g.comp f) x
  rel : ∀ {R : Type} [CommRing R] [Algebra K R], Obj R → Obj R → Prop
  equiv : ∀ {R : Type} [CommRing R] [Algebra K R], Equivalence (rel (R := R))
  preserves : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (i : R →ₐ[K] S) {x y : Obj R}, rel x y → rel (map i x) (map i y)
  detects : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (i : R →ₐ[K] S), Cover i → ∀ {x y : Obj R}, rel (map i x) (map i y) → rel x y

namespace Presentation
variable (P : Presentation K)

def Matches (i : R →ₐ[K] S) (x : P.Obj S) (j : R →ₐ[K] T) (y : P.Obj T) : Prop :=
  ∀ {U : Type} [CommRing U] [Algebra K U] (u : S →ₐ[K] U) (v : T →ₐ[K] U),
    u.comp i = v.comp j → P.rel (P.map u x) (P.map v y)

variable {P} {i : R →ₐ[K] S} {j : R →ₐ[K] T} {k : R →ₐ[K] U}
  {x : P.Obj S} {y : P.Obj T} {z : P.Obj U}

theorem Matches.symm (h : P.Matches i x j y) : P.Matches j y i x :=
  fun u v e => P.equiv.symm (h v u e.symm)

theorem Matches.trans (h : P.Matches i x j y) (hj : Cover j)
    (h' : P.Matches j y k z) : P.Matches i x k z := by
  intro W _ _ u v he
  obtain ⟨D,_,_,a,b,ha,hb⟩ := PhaseTwo.Rep.fppf_square hj (u.comp i)
  apply P.detects a ha
  rw [P.map_comp,P.map_comp]
  exact P.equiv.trans (h (a.comp u) b hb.square)
    (h' b (a.comp v) (hb.square.symm.trans (congrArg a.comp he)))

theorem Matches.push (h : P.Matches i x j y) (v : T →ₐ[K] U) :
    P.Matches i x (v.comp j) (P.map v y) := by
  intro W _ _ a b e
  rw [P.map_comp]
  exact h a (b.comp v) e

variable (P)

/-- A point of the quotient records which representatives it has after
each change of test ring. One compatible local representative determines
all of them. There is no choice of a representative in the data. -/
structure Space (R : Type) [CommRing R] [Algebra K R] where
  has : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → P.Obj S → Prop
  chart : ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (i : R →ₐ[K] S),
    Cover i ∧ ∃ x : P.Obj S, has i x ∧
      ∀ {T : Type} [CommRing T] [Algebra K T] (f : R →ₐ[K] T) (y : P.Obj T),
        has f y ↔ P.Matches i x f y

namespace Space
variable {P} (q : P.Space R)

theorem lift : ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (i : R →ₐ[K] S),
    Cover i ∧ ∃ x : P.Obj S, q.has i x := by
  obtain ⟨S,_,_,i,hi,x,hx,_⟩ := q.chart
  exact ⟨S,_,_,i,hi,x,hx⟩

theorem compatible (hx : q.has i x) (hy : q.has j y) : P.Matches i x j y := by
  obtain ⟨T,_,_,k,hk,z,_,h⟩ := q.chart
  exact Matches.trans (Matches.symm ((h i x).mp hx)) hk ((h j y).mp hy)

theorem iff_matches (hi : Cover i) (hx : q.has i x) (j : R →ₐ[K] T) (y : P.Obj T) :
    q.has j y ↔ P.Matches i x j y := by
  obtain ⟨U,_,_,k,_,z,_,h⟩ := q.chart
  exact ⟨q.compatible hx,fun hy => (h j y).mpr (Matches.trans ((h i x).mp hx) hi hy)⟩

theorem push (hx : q.has i x) (v : S →ₐ[K] T) : q.has (v.comp i) (P.map v x) := by
  obtain ⟨U,_,_,k,_,z,_,h⟩ := q.chart
  exact (h _ _).mpr (Matches.push ((h i x).mp hx) v)

theorem related {x' : P.Obj S} (hx : q.has i x) (hx' : q.has i x') : P.rel x x' := by
  simpa only [P.map_id] using (q.compatible hx hx') (AlgHom.id K S) (AlgHom.id K S) rfl

theorem ext {q r : P.Space R} (hi : Cover i) (hq : q.has i x) (hr : r.has i x) :
    q = r := by
  have eq : @q.has = @r.has := by
    funext T _ _ f y
    exact propext ((q.iff_matches hi hq f y).trans (r.iff_matches hi hr f y).symm)
  cases q
  cases r
  cases eq
  rfl

/-- Restriction is literal precomposition on the tests. -/
def res (f : R →ₐ[K] S) : P.Space S where
  has j y := q.has (j.comp f) y
  chart := by
    obtain ⟨T,_,_,j,hj,y,hy⟩ := q.lift
    obtain ⟨U,_,_,a,b,ha,hb⟩ := PhaseTwo.Rep.fppf_square hj f
    have hx : q.has (a.comp f) (P.map b y) := hb.square.symm ▸ q.push hy b
    refine ⟨U,_,_,a,ha,P.map b y,hx,?_⟩
    intro V _ _ v z
    rw [q.iff_matches (i := j) hj hy]
    constructor
    · intro h W _ _ l r e
      exact (q.compatible hx ((q.iff_matches hj hy _ _).mpr h)) l r (congrArg (fun w => w.comp f) e)
    intro h W _ _ l r e
    obtain ⟨w,⟨wa,wb⟩,_⟩ := hb.lift (r.comp v) l e.symm
    have hw := h w r wa
    rwa [P.map_comp,wb] at hw

theorem res_id : q.res (AlgHom.id K R) = q := rfl

theorem res_comp (f : R →ₐ[K] S) (g : S →ₐ[K] T) :
    (q.res f).res g = q.res (g.comp f) := rfl


theorem res_injective (hi : Cover i) : Function.Injective (fun q : P.Space R => q.res i) := by
  intro q r he
  change q.res i = r.res i at he
  obtain ⟨T,_,_,u,hu,y,hy⟩ := (q.res i).lift
  have hr : (r.res i).has u y := he ▸ hy
  exact ext (cover_comp hu hi) hy hr

end Space
variable {P}

/-- Gluing an orbit represented by one compatible lift. -/
def glue (hi : Cover i) (hx : P.Matches i x i x) : P.Space R where
  has j y := P.Matches i x j y
  chart := ⟨_,_,_,i,hi,x,hx,fun _ _ => Iff.rfl⟩

def proj (P : Presentation K) (x : P.Obj R) : P.Space R :=
  glue (x := x) (cover_id K R) (by
    intro W _ _ u v e
    have he : u = v := e
    rw [he]
    exact P.equiv.refl _)

theorem proj_has (x : P.Obj R) : (P.proj x).has (AlgHom.id K R) x := by
  intro W _ _ u v e
  have he : u = v := e
  rw [he]
  exact P.equiv.refl _

theorem Space.has_iff (q : P.Space R) (i : R →ₐ[K] S) (x : P.Obj S) :
    q.has i x ↔ q.res i = P.proj x := by
  constructor
  · intro h
    exact Space.ext (cover_id K S) h (proj_has x)
  intro h
  change (q.res i).has (AlgHom.id K S) x
  rw [h]
  exact proj_has x

theorem proj_eq {x y : P.Obj R} : P.proj x = P.proj y ↔ P.rel x y := by
  constructor
  · intro h
    have hx : (P.proj x).has (AlgHom.id K R) x := proj_has x
    rw [h] at hx
    exact (P.proj y).related hx (proj_has y)
  intro h
  refine Space.ext (x := y) (cover_id K R) ?_ (proj_has y)
  intro W _ _ u v e
  have he : u = v := e
  rw [he]
  exact P.preserves v h

theorem proj_res (x : P.Obj R) (i : R →ₐ[K] S) :
    (P.proj x).res i = P.proj (P.map i x) :=
  ((P.proj x).has_iff _ _).mp ((P.proj x).push (proj_has x) i)

theorem Space.represented (q : P.Space R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (i : R →ₐ[K] S),
      Cover i ∧ ∃ x : P.Obj S, q.res i = P.proj x := by
  obtain ⟨S,_,_,i,hi,x,hx⟩ := q.lift
  exact ⟨S,_,_,i,hi,x,(q.has_iff i x).mp hx⟩

/-- Effective descent for an arbitrary single affine fppf cover. -/
theorem Space.descend (hi : Cover i) (q : P.Space S)
    (h : ∀ {U : Type} [CommRing U] [Algebra K U] (u v : S →ₐ[K] U),
      u.comp i = v.comp i → q.res u = q.res v) :
    ∃! p : P.Space R, p.res i = q := by
  obtain ⟨T,_,_,j,hj,y,hy⟩ := q.lift
  have e : P.Matches (j.comp i) y (j.comp i) y := by
    intro U _ _ u v hu
    have he := h (u.comp j) (v.comp j) hu
    have hy' := (q.has_iff _ _).mp hy
    rw [←Space.res_comp,←Space.res_comp,hy',proj_res,proj_res] at he
    exact proj_eq.mp he
  have he : (glue (cover_comp hj hi) e).res i = q :=
    Space.ext hj e hy
  exact ⟨_,he,fun _ h' => Space.res_injective hi (h'.trans he.symm)⟩

/-- A rule into another quotient that respects the relation and commutes
with base change has a unique value on every locally represented point. -/
theorem Space.evaluate {Q : Presentation K} (q : P.Space R)
    (a : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → P.Obj S → Q.Space S)
    (ha : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) {x y : P.Obj S},
      P.rel x y → a f x = a f y)
    (hn : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (f : R →ₐ[K] S) (u : S →ₐ[K] T) (x : P.Obj S),
      (a f x).res u = a (u.comp f) (P.map u x)) :
    ∃! z : Q.Space R, ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
      (x : P.Obj S), q.has f x → z.res f = a f x := by
  obtain ⟨S,_,_,i,hi,x,hx⟩ := q.lift
  have c : ∀ {U : Type} [CommRing U] [Algebra K U] (u v : S →ₐ[K] U),
      u.comp i = v.comp i → (a i x).res u = (a i x).res v := by
    intro U _ _ u v e
    rw [hn,hn,e]
    exact ha _ (q.compatible hx hx u v e)
  obtain ⟨z,hz,_⟩ := Space.descend hi (a i x) c
  refine ⟨z,?_,fun t ht => Space.res_injective hi ((ht i x hx).trans hz.symm)⟩
  intro T _ _ f y hy
  obtain ⟨U,_,_,u,v,hu,hv⟩ := PhaseTwo.Rep.fppf_square hi f
  apply Space.res_injective hu
  change (z.res f).res u = (a f y).res u
  rw [Space.res_comp,hv.square,←Space.res_comp,hz,hn,hn,hv.square]
  exact ha _ (q.compatible hx hy v u hv.square.symm)

end Presentation

#print axioms Presentation.Space.descend
#print axioms Presentation.Space.evaluate

end IndB
