import PhaseTwo.ManuscriptPicardFlagTest
import PhaseTwo.ManuscriptPicardResolution

/-!
# From the geometric dual-number test to all test algebras

Let J cut out equality of two flags on a test scheme. Equality at
geometric points makes J nil. If J is nonzero, the first thickening
has a nonzero transverse direction. Lift the common Borel coordinate
by smoothness and compare with the other flag in that direction.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

namespace Incidence

open CharTwo.Symbol.Jets

theorem normalizes_all [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]
    (d : Upper p i) (hj : j.ClosedImmersion) (hs : SmoothConnected H) (hn : Normalizes i j)
    (b : H.Point T) (u : N.Point T) :
    (j.point b)⁻¹ * i.point u * j.point b ∈ (i.point (R := T)).range := by
  let := d.closed.finite_type
  let := hj.finite_type
  let := tensor_finiteType (K := K) (A₁ := B) (A₂ := C)
  let := (hs.product d.space.group).domain p
  let P := Product.tensor K B C
  let f := P.join b.eval u.eval
  let b' : H.Point (B ⊗[K] C) := ⟨P.left⟩
  let u' : N.Point (B ⊗[K] C) := ⟨P.right⟩
  obtain ⟨v,hv⟩ := hn.reduced d.closed b' u'
  have e₁ : Point.extend f (j.point b') = j.point b :=
    congrArg j.point (Point.ext (P.first _ _))
  have e₂ : Point.extend f (i.point u') = i.point u :=
    congrArg i.point (Point.ext (P.second _ _))
  refine ⟨Point.extend f v,?_⟩
  change Point.extend f (i.point v) = _
  rw [hv,map_mul,map_mul,map_inv,e₁,e₂]

variable [Algebra.FiniteType K A]

theorem Geometric.square_zero (d : Geometric p i j) (u : Upper p i)
    (hj : j.ClosedImmersion) {x g z z' : G.Point T} (hx : GenericAt p x) (hg : Admits i x g)
    (hz : Admits i x (g*z)) (hz' : Admits i x (g*z')) (hb : z' ∈ (j.point (R := T)).range)
    {J : Ideal T} (hm : ∀ a, z.eval a - z'.eval a ∈ J)
    (hJ : J = Ideal.map z.eval.toRingHom (RingHom.ker j.pull.toRingHom)) (hn : J^2 = ⊥) :
    J = ⊥ := by
  subst J
  let := Algebra.FiniteType.isNoetherianRing K A
  by_contra h
  have hf := (Ideal.fg_of_isNoetherianRing (RingHom.ker j.pull.toRingHom)).map z.eval.toRingHom
  obtain ⟨L,_,_,_,w,b,hm',hs⟩ := exists_probe K hf h (fun y hy => ⟨2,by
    have h' := Ideal.pow_mem_pow hy 2
    rw [hn] at h'
    exact h'⟩)
  apply hs
  refine w.detect (f := z.eval) (fun a ha => ?_) b hm'
  have he : w.test ((pair hm).eval a) = 0 :=
    (hj.points _).mp (d.test u w hx hg hz hz' hm) ha
  have hb' : z'.eval a = 0 := (hj.points _).mp hb ha
  have h₁ := w.linear_part ((pair hm).eval a)
  change DualTest.slope K L (w.test ((pair hm).eval a)) = w.slope (z.eval a - z'.eval a) at h₁
  rwa [he,map_zero,hb',sub_zero,eq_comm] at h₁

theorem Geometric.equal (d : Geometric p i j) (u : Upper p i)
    (hj : j.ClosedImmersion) (hs : H.Smooth)
    (hn : ∀ (S : Type) [CommRing S] [Algebra K S] (b : H.Point S) (v : N.Point S),
      (j.point b)⁻¹ * i.point v * j.point b ∈ (i.point (R := S)).range)
    {x g h : G.Point T} (hx : GenericAt p x) (hg : Admits i x g) (hh : Admits i x h) :
    g⁻¹*h ∈ (j.point (R := T)).range := by
  let z := g⁻¹*h
  let I := Ideal.map z.eval.toRingHom (RingHom.ker j.pull.toRingHom)
  have hnil (y : T) (hy : y ∈ I) : IsNilpotent y := by
    apply geometric_nilpotent (K := K)
    intro L _ _ _ f
    have hi : I ≤ RingHom.ker f.toRingHom :=
      Ideal.map_le_iff_le_comap.mpr ((hj.points _).mp (d.points u f hx hg hh))
    exact hi hy
  let q := Ideal.Quotient.mkₐ K (I^2)
  have hle : I^2 ≤ I := Ideal.pow_le_self (by decide)
  let r := Ideal.Quotient.factorₐ K hle
  let J := RingHom.ker r.toRingHom
  have hmap : J = I.map q.toRingHom := Ideal.Quotient.factor_ker hle
  have hsq : J^2 = ⊥ := by
    rw [hmap]
    exact (Ideal.map_pow q.toRingHom I 2).symm.trans (Ideal.map_quotient_self _)
  have hB : Point.extend (Ideal.Quotient.mkₐ K I) z ∈ (j.point (R := T ⧸ I)).range := by
    apply (hj.points _).mpr
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  obtain ⟨b,hb⟩ := hB
  have hz' (y w : T ⧸ I^2) (hy : r y = 0) (hw : r w = 0) : y*w = 0 := by
    have hi : y*w ∈ J*J := Ideal.mul_mem_mul (show y ∈ J from hy) (show w ∈ J from hw)
    rw [← sq,hsq] at hi
    exact hi
  obtain ⟨a,ha⟩ := hs r (Ideal.Quotient.factor_surjective hle) hz' b.eval
  let z' := j.point (⟨a⟩ : H.Point (T ⧸ I^2))
  have he : Point.extend r z' = Point.extend (Ideal.Quotient.mkₐ K I) z :=
    (congrArg j.point (Point.ext ha)).trans hb
  have hm (t : A) : (Point.extend q z).eval t - z'.eval t ∈ J := by
    change r _ = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun y : G.Point (T ⧸ I) => y.eval t) he.symm
  have hz : Admits i x (g*z) := by rw [show g*z = h from mul_inv_cancel_left _ _]; exact hh
  have hb' : z' ∈ (j.point (R := T ⧸ I^2)).range := ⟨_,rfl⟩
  have hJ : J = ⊥ := d.square_zero u hj (generic_extend hx q) (hg.extend q)
    (by rw [← map_mul]; exact hz.extend q) ((hg.extend q).flag hb' (hn _)) hb' hm
    (by rw [hmap]; exact Ideal.map_map _ _) hsq
  have hi : I ≤ I*I := by
    rw [hmap,Ideal.map_eq_bot_iff_le_ker] at hJ
    rw [← sq]
    exact fun y hy => Ideal.Quotient.eq_zero_iff_mem.mp (hJ hy)
  let := Algebra.FiniteType.isNoetherianRing K A
  have hf := (Ideal.fg_of_isNoetherianRing (RingHom.ker j.pull.toRingHom)).map z.eval.toRingHom
  obtain ⟨e,he,hf⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I I hf hi
  have hid : IsIdempotentElem e := hf e he
  have he' := hid.eq_zero_of_isNilpotent (hnil _ he)
  apply (hj.points _).mpr
  intro t ht
  have h₁ := hf (z.eval t) (Ideal.mem_map_of_mem _ ht)
  rw [he',zero_smul] at h₁
  exact h₁.symm

theorem Geometric.unique [Fact p.Prime] [CharP K p] (d : Geometric p i j) (u : Upper p i)
    (hj : j.ClosedImmersion) (hs : SmoothConnected H) (hn : Normalizes i j) :
    UniqueFlag p i j := by
  intro T _ _ g h a b he hx
  have hg : Admits i (g * i.point a * g⁻¹) g := ⟨a,by group⟩
  refine d.equal u hj hs.smooth (fun _ _ _ => normalizes_all u hj hs hn) hx hg ?_
  rw [he]
  exact ⟨b,by group⟩

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
