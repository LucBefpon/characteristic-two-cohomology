import PhaseTwo.ChartAway

/-!
# Prescribing torus coordinates over the central quotient

The open product has affine coordinates for the moving roots and
coordinates one less than the torus units for the transverse torus.
The universal point of the product lifts uniquely to the centralizer.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

open MvPolynomial
variable {r : ℕ} {T : N.Torus r} {ι : Type} (d : Frame T)
    (f : N.rightInvariants T.τ.range →ₐ[K] C)

theorem normalized [Infinite K] {p : N.rightInvariants T.τ.range →ₐ[K] R}
    (hp : IsUnit (p d.disc)) {e : Fin r → R} (he : ∀ k, IsUnit (e k)) :
    ∃! b : N.Point R, b.eval.comp (N.rightInvariants T.τ.range).val = p ∧
      ∀ k, b.eval (d.u k) = e k := by
  let t := fun k => (he k).unit
  let a := T.splitMap.hom R t
  obtain ⟨x,⟨hx,hp'⟩,_⟩ := d.local_section hp
  refine ⟨x*a,⟨AlgHom.ext (fun c => (Frame.invariant_test x t c.property).trans
    (DFunLike.congr_fun hp' c)),fun k => ?_⟩,?_⟩
  · rw [show a = _ from rfl,(d.up k).test,Torus.chartIndex_eval,hx k,mul_one]
    rfl
  rintro b ⟨hb,hb'⟩
  apply mul_inv_eq_iff_eq_mul.mp
  rw [show a = _ from rfl,← map_inv]
  refine d.unique hp (fun k => ?_) hx
    (AlgHom.ext (fun c => (Frame.invariant_test b t⁻¹ c.property).trans
      (DFunLike.congr_fun hb c))) hp'
  rw [(d.up k).test,Torus.chartIndex_eval,hb']
  exact (he k).unit.inv_val

abbrev Space (ι : Type) (r : ℕ) (C : Type) [CommRing C] := MvPolynomial (ι ⊕ Fin r) C

def divisor (ι : Type) : Space ι r C :=
  MvPolynomial.C (f d.disc) * ∏ k, (1 + X (Sum.inr k))

abbrev Piece (ι : Type) := Localization.Away (divisor d f ι)

abbrev embed (ι : Type) : Space ι r C →ₐ[K] Piece d f ι := loc K (divisor d f ι)

def baseMap (ι : Type) : C →ₐ[K] Piece d f ι :=
  (embed d f ι).comp (constants K _ C)

def outer (i : ι) : Piece d f ι := embed d f ι (X (Sum.inl i))

def innerValue (ι : Type) (k : Fin r) : Piece d f ι := embed d f ι (1 + X (Sum.inr k))

theorem all_units (ι : Type) :
    IsUnit ((baseMap d f ι).comp f d.disc) ∧ ∀ k, IsUnit (innerValue d f ι k) := by
  have hu : IsUnit (embed d f ι (divisor d f ι)) := loc_unit K _
  change IsUnit (embed d f ι (MvPolynomial.C (f d.disc) * ∏ k, (1 + X (Sum.inr k)))) at hu
  rw [map_mul,IsUnit.mul_iff,map_prod,IsUnit.prod_iff] at hu
  exact ⟨hu.1,fun k => hu.2 k (Finset.mem_univ _)⟩

structure Coordinates (ι : Type) where
  b : N.Point (Piece d f ι)
  proj : b.eval.comp (N.rightInvariants T.τ.range).val = (baseMap d f ι).comp f
  torus : ∀ k, b.eval (d.u k) = innerValue d f ι k

theorem coordinates [Infinite K] (ι : Type) : Nonempty (Coordinates d f ι) := by
  obtain ⟨b,⟨h,h'⟩,_⟩ := normalized d (all_units d f ι).1 (all_units d f ι).2
  exact ⟨⟨b,h,h'⟩⟩

variable {d f}

theorem coord_unique [Infinite K] (l : Coordinates d f ι) (v : Piece d f ι →ₐ[K] R)
    (b : N.Point R) (hp : b.eval.comp (N.rightInvariants T.τ.range).val =
      v.comp ((baseMap d f ι).comp f)) (ht : ∀ k, b.eval (d.u k) = v (innerValue d f ι k)) :
    Point.extend v l.b = b := by
  apply (normalized d (p := v.comp ((baseMap d f ι).comp f)) ((all_units d f ι).1.map v) (e := v ∘ innerValue d f ι)
    (fun k => ((all_units d f ι).2 k).map v)).unique
  · exact ⟨(AlgHom.comp_assoc _ _ _).trans (congrArg (v.comp ·) l.proj),
      fun k => congrArg v (l.torus k)⟩
  · exact ⟨hp,ht⟩

def originAt (p : C →ₐ[K] K) (ι : Type) (r : ℕ) : Space ι r C →ₐ[K] K :=
  poly p 0

theorem divisor_at {p : C →ₐ[K] K}
    (hp : p.comp f = N.ε.comp (N.rightInvariants T.τ.range).val) :
    originAt p ι r (divisor d f ι) = 1 := by
  have he : p (f d.disc) = 1 := (DFunLike.congr_fun hp d.disc).trans d.disc_one
  simp only [originAt,divisor,map_mul,poly_C,he,one_mul,map_prod,map_add,map_one,poly_X,
    Pi.zero_apply,add_zero,Finset.prod_const_one]

def mark {p : C →ₐ[K] K}
    (hp : p.comp f = N.ε.comp (N.rightInvariants T.τ.range).val)
    (d : Frame T) (ι : Type) : Piece d f ι →ₐ[K] K :=
  awayLiftAlgHom (originAt p ι r) (by rw [divisor_at hp];exact isUnit_one)

theorem mark_embed {p : C →ₐ[K] K}
    (hp : p.comp f = N.ε.comp (N.rightInvariants T.τ.range).val) :
    (mark hp d ι).comp (embed d f ι) = originAt p ι r := loc_eval _

end
end PhaseTwo.Chart
