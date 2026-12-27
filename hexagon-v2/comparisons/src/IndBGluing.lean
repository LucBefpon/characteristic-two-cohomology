import IndBCovers
import IndBParts

/-!
The two quotients take finite disjoint unions of affines to products.
In particular the single-cover descent test does not discard families
whose local lifts use different test algebras on the different pieces.
-/
noncomputable section
namespace IndB.Disjoint
open Presentation
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S T U V W : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
  [CommRing W] [Algebra K W] {P : Presentation K}

private theorem relate {p q : P.Space R} {i : R →ₐ[K] S} {j : R →ₐ[K] T}
    {x : P.Obj S} {y : P.Obj T} (hx : p.has i x) (hy : q.has j y)
    {u : S →ₐ[K] U} {v : T →ₐ[K] U} (e : u.comp i = v.comp j)
    (a : U →ₐ[K] V) (he : p.res (a.comp (u.comp i)) = q.res (a.comp (u.comp i))) :
    P.rel (P.map a (P.map u x)) (P.map a (P.map v y)) := by
  apply proj_eq.mp
  rw [←proj_res,←proj_res,←proj_res,←proj_res,←(p.has_iff i x).mp hx,←(q.has_iff j y).mp hy,
    Space.res_comp,Space.res_comp,Space.res_comp,Space.res_comp]
  change p.res (a.comp (u.comp i)) = q.res (a.comp (v.comp j))
  rw [he,e]

variable (H : Parts P)

include H in
theorem test_two (w : R × S →ₐ[K] V) (p q : P.Space V)
    (h : ∀ {A : Type} [CommRing A] [Algebra K A] (a : V →ₐ[K] A) (l : R →ₐ[K] A),
      a.comp w = l.comp (AlgHom.fst K R S) → p.res a = q.res a)
    (k : ∀ {A : Type} [CommRing A] [Algebra K A] (a : V →ₐ[K] A) (l : S →ₐ[K] A),
      a.comp w = l.comp (AlgHom.snd K R S) → p.res a = q.res a) : p = q := by
  obtain ⟨T,_,_,i,hi,x,hx⟩ := p.lift
  obtain ⟨U,_,_,j,hj,y,hy⟩ := q.lift
  refine Space.ext hi hx ((q.iff_matches hj hy i x).mpr ?_)
  intro W _ _ u v e
  obtain ⟨A,B,_,_,_,_,a,b,hab,ha,hb⟩ := split ((u.comp j).comp w)
  apply H.detect hab
  · obtain ⟨l,hl⟩ := factors_fst ((a.comp (u.comp j)).comp w) ha
    exact relate hy hx e a (h _ l hl.symm).symm
  obtain ⟨l,hl⟩ := factors_snd ((b.comp (u.comp j)).comp w) hb
  exact relate hy hx e b (k _ l hl.symm).symm

include H in
theorem separate (p q : P.Space (R × S))
    (h : p.res (AlgHom.fst K R S) = q.res (AlgHom.fst K R S))
    (k : p.res (AlgHom.snd K R S) = q.res (AlgHom.snd K R S)) : p = q := by
  apply test_two H (AlgHom.id K (R × S))
  · intro A _ _ a l e
    rw [AlgHom.comp_id] at e
    rw [e,←Space.res_comp,←Space.res_comp,h]
  intro A _ _ a l e
  rw [AlgHom.comp_id] at e
  rw [e,←Space.res_comp,←Space.res_comp,k]

private theorem first {p : P.Space R} {i : R →ₐ[K] T} {j : S →ₐ[K] U}
    {z : P.Obj (T × U)} (hx : p.has i (P.map (AlgHom.fst K T U) z))
    {u v : T × U →ₐ[K] W} (e : u.comp (i.prodMap j) = v.comp (i.prodMap j))
    {a : W →ₐ[K] V} (ha : a ((u.comp (i.prodMap j)) (0,1)) = 0) :
    P.rel (P.map a (P.map u z)) (P.map a (P.map v z)) := by
  have h : (i.prodMap j) (0,1) = (0,1) := Prod.ext (map_zero i) (map_one j)
  have hb := ha
  rw [e] at hb
  rw [AlgHom.comp_apply,h] at ha hb
  obtain ⟨l,hl⟩ := factors_fst (a.comp u) ha
  obtain ⟨r,hr⟩ := factors_fst (a.comp v) hb
  have elr : l.comp i = r.comp i := by
    apply AlgHom.ext
    intro t
    exact (DFunLike.congr_fun hl ((i.prodMap j) (t,0))).trans
      ((congrArg a (DFunLike.congr_fun e (t,0))).trans
        (DFunLike.congr_fun hr ((i.prodMap j) (t,0))).symm)
  rw [P.map_comp,P.map_comp,←hl,←hr,←P.map_comp,←P.map_comp]
  exact p.compatible hx hx l r elr

private theorem second {q : P.Space S} {i : R →ₐ[K] T} {j : S →ₐ[K] U}
    {z : P.Obj (T × U)} (hy : q.has j (P.map (AlgHom.snd K T U) z))
    {u v : T × U →ₐ[K] W} (e : u.comp (i.prodMap j) = v.comp (i.prodMap j))
    {b : W →ₐ[K] V} (hb : b ((u.comp (i.prodMap j)) (1,0)) = 0) :
    P.rel (P.map b (P.map u z)) (P.map b (P.map v z)) := by
  have h : (i.prodMap j) (1,0) = (1,0) := Prod.ext (map_one i) (map_zero j)
  have ha := hb
  rw [e] at ha
  rw [AlgHom.comp_apply,h] at hb ha
  obtain ⟨l,hl⟩ := factors_snd (b.comp u) hb
  obtain ⟨r,hr⟩ := factors_snd (b.comp v) ha
  have elr : l.comp j = r.comp j := by
    apply AlgHom.ext
    intro t
    exact (DFunLike.congr_fun hl ((i.prodMap j) (0,t))).trans
      ((congrArg b (DFunLike.congr_fun e (0,t))).trans
        (DFunLike.congr_fun hr ((i.prodMap j) (0,t))).symm)
  rw [P.map_comp,P.map_comp,←hl,←hr,←P.map_comp,←P.map_comp]
  exact q.compatible hy hy l r elr

include H in
theorem combine (p : P.Space R) (q : P.Space S) :
    ∃! w : P.Space (R × S), w.res (AlgHom.fst K R S) = p ∧ w.res (AlgHom.snd K R S) = q := by
  obtain ⟨T,_,_,i,hi,x,hx⟩ := p.lift
  obtain ⟨U,_,_,j,hj,y,hy⟩ := q.lift
  obtain ⟨z,h₁,h₂⟩ := H.pair x y
  have m : P.Matches (i.prodMap j) z (i.prodMap j) z := by
    intro W _ _ u v e
    obtain ⟨A,B,_,_,_,_,a,b,hab,ha,hb⟩ := split (u.comp (i.prodMap j))
    exact H.detect hab (first (p := p) (z := z) (by rw [h₁]; exact hx) e ha)
      (second (q := q) (z := z) (by rw [h₂]; exact hy) e hb)
  let w : P.Space (R × S) := glue (P := P) (x := z) (cover_pair hi hj) m
  have hz : w.has (i.prodMap j) z := m
  have hw : w.res (AlgHom.fst K R S) = p := by
    refine Space.ext hi ?_ hx
    rw [←h₁]
    exact w.push hz (AlgHom.fst K T U)
  have hw' : w.res (AlgHom.snd K R S) = q := by
    refine Space.ext hj ?_ hy
    rw [←h₂]
    exact w.push hz (AlgHom.snd K T U)
  exact ⟨w,⟨hw,hw'⟩,fun z h => separate H z w (h.1.trans hw.symm) (h.2.trans hw'.symm)⟩

include H in
theorem empty (R : Type) [CommRing R] [Algebra K R] [Subsingleton R] :
    ∃! _ : P.Space R, True := by
  obtain ⟨⟨x⟩,_⟩ := H.empty (T := R)
  refine ⟨P.proj x,trivial,?_⟩
  intro q _
  obtain ⟨T,_,_,i,hi,y,hy⟩ := q.represented
  have : Subsingleton T := subsingleton_of_zero_eq_one
    ((map_zero i).symm.trans ((congrArg i (Subsingleton.elim 0 1)).trans (map_one i)))
  apply Space.res_injective hi
  change q.res i = (P.proj x).res i
  rw [hy,proj_res,H.empty.2 y (P.map i x)]

#print axioms combine
#print axioms empty
end IndB.Disjoint
