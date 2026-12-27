import IndBQuotient
import Mathlib.Algebra.Algebra.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Splitting an affine test along two complementary idempotents. The two
orbit relations can be detected jointly after such a splitting.
-/
noncomputable section
namespace IndB.Disjoint
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S T U V : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]

def Joint (a : T →ₐ[K] U) (b : T →ₐ[K] V) : Prop :=
  ∀ x y, a x = a y → b x = b y → x = y

theorem split (w : R × S →ₐ[K] T) :
    ∃ (U V : Type) (_ : CommRing U) (_ : Algebra K U) (_ : CommRing V) (_ : Algebra K V)
      (a : T →ₐ[K] U) (b : T →ₐ[K] V),
      Joint a b ∧ a (w (0,1)) = 0 ∧ b (w (1,0)) = 0 := by
  let e := w (1,0)
  let d := w (0,1)
  have sum : e+d = 1 := by
    rw [show e = w (1,0) from rfl,show d = w (0,1) from rfl,←map_add]
    rw [show ((1:R),(0:S))+(0,1) = 1 from Prod.ext (add_zero _) (zero_add _),map_one]
  have mul : e*d = 0 := by
    change w (1,0) * w (0,1) = _
    rw [←map_mul]
    rw [show ((1:R),(0:S))*(0,1) = 0 from Prod.ext (mul_zero _) (zero_mul _),map_zero]
  let I := Ideal.span {d}
  let J := Ideal.span {e}
  let a := Ideal.Quotient.mkₐ K I
  let b := Ideal.Quotient.mkₐ K J
  refine ⟨T ⧸ I,T ⧸ J,_,_,_,_,a,b,?_,Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton d)),Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton e))⟩
  intro x y hx hy
  have hi : x-y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show a (x-y) = 0 by
    rw [map_sub,hx,sub_self])
  have hj : x-y ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (show b (x-y) = 0 by
    rw [map_sub,hy,sub_self])
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hi
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp hj
  have he : e * (x-y) = 0 := by rw [hr,←mul_assoc,mul,zero_mul]
  have hd : d * (x-y) = 0 := by rw [hs,←mul_assoc,mul_comm d e,mul,zero_mul]
  apply sub_eq_zero.mp
  exact (one_mul (x-y)).symm.trans (by rw [←sum,add_mul,he,hd,zero_add])

theorem factors_fst (w : R × S →ₐ[K] T) (h : w (0,1) = 0) :
    ∃ p : R →ₐ[K] T, p.comp (AlgHom.fst K R S) = w := by
  have hs : Function.Surjective (AlgHom.fst K R S) := fun r => ⟨(r,0),rfl⟩
  have hk : RingHom.ker (AlgHom.fst K R S).toRingHom ≤ RingHom.ker w.toRingHom := by
    intro x hx
    have he : x = (0,1) * x := Prod.ext ((show x.1 = 0 from hx).trans (zero_mul _).symm)
      (one_mul _).symm
    exact (congrArg w he).trans (by rw [map_mul,h,zero_mul])
  exact ⟨_,AlgHom.liftOfSurjective_comp _ hs w hk⟩

theorem factors_snd (w : R × S →ₐ[K] T) (h : w (1,0) = 0) :
    ∃ p : S →ₐ[K] T, p.comp (AlgHom.snd K R S) = w := by
  have hs : Function.Surjective (AlgHom.snd K R S) := fun s => ⟨(0,s),rfl⟩
  have hk : RingHom.ker (AlgHom.snd K R S).toRingHom ≤ RingHom.ker w.toRingHom := by
    intro x hx
    have he : x = (1,0) * x := Prod.ext (one_mul _).symm
      ((show x.2 = 0 from hx).trans (zero_mul _).symm)
    exact (congrArg w he).trans (by rw [map_mul,h,zero_mul])
  exact ⟨_,AlgHom.liftOfSurjective_comp _ hs w hk⟩

/-- Conditions on the original representatives and their orbit relation. -/
structure Parts (P : Presentation K) : Prop where
  pair : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (x : P.Obj R) (y : P.Obj S), ∃ z : P.Obj (R × S),
      P.map (AlgHom.fst K R S) z = x ∧ P.map (AlgHom.snd K R S) z = y
  detect : ∀ {T U V : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    [CommRing V] [Algebra K V] {a : T →ₐ[K] U} {b : T →ₐ[K] V}, Joint a b →
    ∀ {x y : P.Obj T}, P.rel (P.map a x) (P.map a y) →
      P.rel (P.map b x) (P.map b y) → P.rel x y
  empty : ∀ {T : Type} [CommRing T] [Algebra K T] [Subsingleton T], Nonempty (P.Obj T) ∧
    ∀ x y : P.Obj T, x = y

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {D : AffineGroup K B} {j : D.Hom G}
  (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)

include hj in
theorem move_pair {a : T →ₐ[K] U} {b : T →ₐ[K] V} (hab : Joint a b)
    {g g' : G.Point T} {u : D.Point U} {v : D.Point V}
    (hu : Point.extend a g' = Point.extend a g * (j.point u)⁻¹)
    (hv : Point.extend b g' = Point.extend b g * (j.point v)⁻¹) :
    ∃ c : D.Point T, g' = g * (j.point c)⁻¹ ∧ Point.extend a c = u ∧ Point.extend b c = v := by
  have h₁ : Point.extend a (g'⁻¹ * g) = j.point u := by
    rw [map_mul,map_inv,hu,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  have h₂ : Point.extend b (g'⁻¹ * g) = j.point v := by
    rw [map_mul,map_inv,hv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  have hm : g'⁻¹ * g ∈ (j.point (R := T)).range := by
    apply (hj.points _).mpr
    intro x hx
    apply hab ((g'⁻¹ * g).eval x) 0
    · change (Point.extend a (g'⁻¹ * g)).eval x = a 0
      rw [h₁,Hom.point_eval,show j.pull x = 0 from hx,map_zero,map_zero]
    change (Point.extend b (g'⁻¹ * g)).eval x = b 0
    rw [h₂,Hom.point_eval,show j.pull x = 0 from hx,map_zero,map_zero]
  obtain ⟨c,hc⟩ := hm
  refine ⟨c,?_,hj.injective ?_,hj.injective ?_⟩
  · rw [hc,mul_inv_rev,inv_inv,←mul_assoc,mul_inv_cancel,one_mul]
  · change Point.extend a (j.point c) = j.point u
    rw [hc,h₁]
  change Point.extend b (j.point c) = j.point v
  rw [hc,h₂]

theorem coset_parts : Parts (cosets hj) where
  pair x y := ⟨⟨x.eval.prod y.eval⟩,rfl,rfl⟩
  detect := by
    rintro T U V _ _ _ _ _ _ a b hab x y ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨c,hc,_⟩ := move_pair hj hab hu hv
    exact ⟨c,hc⟩
  empty := by
    intro S _ _ _
    exact ⟨⟨(1 : G.Point S)⟩,fun _ _ => Point.ext (AlgHom.ext (fun _ => Subsingleton.elim _ _))⟩

theorem bundle_parts : Parts (bundle hj χ) where
  pair x y := ⟨(⟨x.1.eval.prod y.1.eval⟩,(x.2,y.2)),rfl,rfl⟩
  detect := by
    rintro T U V _ _ _ _ _ _ a b hab x y ⟨u,hu,hs⟩ ⟨v,hv,ht⟩
    obtain ⟨c,hc,rfl,rfl⟩ := move_pair hj hab hu hv
    refine ⟨c,hc,hab _ _ ?_ ?_⟩
    · rw [map_mul,char_map]
      exact hs
    rw [map_mul,char_map]
    exact ht
  empty := by
    intro S _ _ _
    exact ⟨⟨((1 : G.Point S),(0 : S))⟩,fun _ _ =>
      Prod.ext (Point.ext (AlgHom.ext (fun _ => Subsingleton.elim _ _))) (Subsingleton.elim _ _)⟩

end IndB.Disjoint
