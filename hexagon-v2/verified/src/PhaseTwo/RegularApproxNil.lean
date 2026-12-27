import PhaseTwo.RegularLiftDefect
import PhaseTwo.RegularLiftCoordinates
import CharTwo.SymbolIndexReductive

/-!
# Smooth lifts of regular families across a nil ideal

Finite presentation controls errors of the algebra equations in the
ring of regular functions. Each individual error has values contained
in a finitely generated subideal, hence a uniform nilpotence exponent.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}
variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

theorem correct_nil {D : Type} [CommRing D] [Algebra L D] (hs : Y.Smooth)
    (q : R →ₐ[L] S) (hn : ∀ r, q r = 0 → IsNilpotent r) (f : B →ₐ[L] S)
    (p : D →ₐ[L] B) (hp : Function.Surjective p) (hg : (RingHom.ker p.toRingHom).FG)
    (g : D →ₐ[L] R) (he : q.comp g = f.comp p) : ∃ u : B →ₐ[L] R, q.comp u = f := by
  let I := (RingHom.ker p.toRingHom).map g.toRingHom
  have hi : I ≤ RingHom.ker q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change q (g z) = 0
    rw [← AlgHom.comp_apply,he,AlgHom.comp_apply]
    exact (congrArg f (RingHom.mem_ker.mp hz)).trans (map_zero f)
  have hnil : IsNilpotent I := CoverField.nil_ideal (Ideal.FG.map hg g.toRingHom) (fun x hx =>
    mem_nilradical.mpr (hn _ (RingHom.mem_ker.mp (hi hx))))
  let w := Ideal.Quotient.mkₐ L I
  have hk : RingHom.ker p ≤ RingHom.ker (w.comp g) :=
    fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem g.toRingHom hz)
  let v := AlgHom.liftOfSurjective p hp (w.comp g) hk
  have hv : v.comp p = w.comp g := AlgHom.liftOfSurjective_comp _ _ _ _
  obtain ⟨u,hu⟩ := Y.smooth_iff_lifts_nilpotents.mp hs R I hnil v
  refine ⟨u,AlgHom.ext fun b => ?_⟩
  obtain ⟨z,rfl⟩ := hp b
  have h : u (p z) - g z ∈ I := Ideal.Quotient.eq.mp
    ((DFunLike.congr_fun hu (p z)).trans (DFunLike.congr_fun hv z))
  have e := RingHom.mem_ker.mp (hi h)
  rw [map_sub,sub_eq_zero] at e
  exact e.trans (DFunLike.congr_fun he z)

theorem smooth_lift_nil [Algebra.FiniteType L B] (hs : Y.Smooth)
    (q : R →ₐ[L] S) (hq : Function.Surjective q)
    (hn : ∀ r, q r = 0 → IsNilpotent r) (f : B →ₐ[L] S) :
    ∃ u : B →ₐ[L] R, q.comp u = f := by
  let : Algebra.FinitePresentation L B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n,p,hp,hg⟩ := Algebra.FinitePresentation.out (R := L) (A := B)
  choose a ha using fun j : Fin n => hq (f (p (MvPolynomial.X j)))
  let g : MvPolynomial (Fin n) L →ₐ[L] R := MvPolynomial.aeval a
  have he : q.comp g = f.comp p := by
    apply MvPolynomial.algHom_ext
    intro j
    change q (MvPolynomial.aeval a (MvPolynomial.X j)) = f (p (MvPolynomial.X j))
    rw [MvPolynomial.aeval_X,ha]
  exact correct_nil (Y := Y) hs q hn f p hp hg g he

theorem change_nil (v : Ω → A →ₐ[E] E) (i : E →+* R) (q : R →ₐ[L] S)
    (hn : ∀ r, q r = 0 → IsNilpotent r) (f : values v i) (hf : change v i q f = 0) :
    IsNilpotent f := by
  have he (x : Ω) : f.val x ∈ RingHom.ker q := RingHom.mem_ker.mpr
    (congrArg (fun z : values v (q.toRingHom.comp i) => z.val x) hf)
  obtain ⟨J,hJ,hj,hf'⟩ := finite_ideal f.property he
  obtain ⟨n,hn'⟩ := CoverField.nil_ideal hJ (fun x hx =>
    mem_nilradical.mpr (hn x (RingHom.mem_ker.mp (hj hx))))
  refine ⟨n,Subtype.ext ?_⟩
  funext x
  have hmem : (f.val x)^n ∈ J^n := Ideal.pow_mem_pow (hf' x) n
  rw [hn',Ideal.zero_eq_bot,Ideal.mem_bot] at hmem
  simpa only [Subalgebra.coe_pow,Pi.pow_apply,Subalgebra.coe_zero,Pi.zero_apply] using hmem

theorem family_lift_nil [Algebra.FiniteType L B] (v : Ω → A →ₐ[E] E) (i : E →+* R)
    (hs : Y.Smooth) {q : R →ₐ[L] S} (hq : Function.Surjective q)
    (hn : ∀ r, q r = 0 → IsNilpotent r)
    {u : Ω → Y.Point S} (hu : Family v (q.toRingHom.comp i) u) :
    ∃ f : Ω → Y.Point R, Family v i f ∧ ∀ x, Point.extend q (f x) = u x := by
  obtain ⟨a,ha⟩ := smooth_lift_nil (Y := Y) hs (change v i q) (change_surjective v i hq)
    (change_nil v i q hn) hu.coordinates
  refine ⟨fun x => ⟨(atValue L v i x).comp a⟩,fun b => (a b).property,fun x => ?_⟩
  apply Point.ext
  apply AlgHom.ext
  intro b
  exact congrArg (fun z : values v (q.toRingHom.comp i) => z.val x) (DFunLike.congr_fun ha b)

end
end PhaseTwo.RegularLift
