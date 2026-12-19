import CharTwo.ArcOrbits

/-!
# Borel density on the involution variety from the tangent test

An orbit of a nonzero specialization sweeps all the nonzero fibers by
torus conjugation. Vanishing on that orbit kills each leading coefficient
by the tangent test on punctured sections. The argument uses no
dimension comparison for the involution variety.
-/
namespace CharTwo.AffineGroup.Arc
open Symbol Vertex Polynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (c : G.Arc K)

/-- The nonzero specializations lie in a single torus orbit. -/
def Sweeps (F : G.Flag) : Prop := ∀ z : Kˣ, ∃ r ∈ F.T.τ.range,
    c.specialize z = r * c.specialize 1 * r⁻¹

theorem specialization_at (g : G.Point K) (a : A) (t : K) :
    (mapAlgHom g.eval (c.orbit.family a)).eval t = (g * c.specialize t * g⁻¹).eval a := by
  rw [c.orbit_eval]
  have he := congrArg (fun x : G.Point K => x.eval a) (c.conjugated_atScalar g t)
  rw [Point.extend_eval,atScalar_eval,Algebra.algebraMap_self_apply] at he
  exact he

theorem orbit_regular (y g : G.Point K) (a : A) :
    G.regular (orbitValue y a) g = (g*y*g⁻¹).eval a := by
  change (Point.extend g.eval (G.generic * base A y * G.generic⁻¹)).eval a = _
  rw [map_mul,map_mul,map_inv,extend_generic,extend_base]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] (s : G.Smooth)

theorem orbit_polynomial (h : c.Sweeps F) {x : G.T}
    (hz : ∀ u ∈ F.U, ∀ t ∈ F.T.τ.range, G.regular (c.pullTate s x) (u⁻¹*t⁻¹) = 0)
    (u : G.Point K) (hu : u ∈ F.U) (t : G.Point K) (ht : t ∈ F.T.τ.range) :
    mapAlgHom (u⁻¹*t⁻¹).eval (c.orbit.evaluate x) = 0 := by
  obtain ⟨a,rfl⟩ := cls_surjective _ x
  apply poly_units_ext
  intro z
  obtain ⟨r,hr,he⟩ := h z
  have h₀ := hz u hu (r⁻¹*t) (F.T.τ.range.mul_mem (F.T.τ.range.inv_mem hr) ht)
  rw [pullTate_cls, orbit_regular, mul_inv_rev, inv_inv] at h₀
  change (mapAlgHom _ (c.orbit.family a.val)).eval _ = _
  rw [c.specialization_at,he,eval_zero]
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using h₀

variable [IsDomain A] [IsReduced ↥(Puncture G.polyD)]

theorem tate_borel {d : F.Data} (h : c.Sweeps F) (ht : c.tangent ≠ 0)
    (hd : DenseBorel d.boundedWeights c.tangent) (inj : Function.Injective c.orbit.evaluate)
    {x : G.T} (hz : ∀ u ∈ F.U, ∀ t ∈ F.T.τ.range,
      G.regular (c.pullTate s x) (u⁻¹*t⁻¹) = 0) : x = 0 := by
  apply c.orbit.separated inj
  intro n
  induction n with
  | zero => exact mem_zero _ _
  | succ n ih =>
    apply mem_along.mpr
    apply (divisible_succ_iff (mem_along.mp ih)).mpr
    change (c.orbit.evaluate x).coeff n = 0
    rw [← c.evSections_sectionMap ht s hd.dominant ih]
    apply hd.zero
    intro u hu t ht'
    rw [c.evSections_sectionMap]
    have he := congrArg (fun p : K[X] => p.coeff n) (c.orbit_polynomial s h hz u hu t ht')
    exact (coeff_map (u⁻¹*t⁻¹).eval.toRingHom n).symm.trans (he.trans (Polynomial.coeff_zero n))

theorem involution_dense {d : F.Data} (h : c.Sweeps F) (ht : c.tangent ≠ 0)
    (hd : DenseBorel d.boundedWeights c.tangent) (inj : Function.Injective c.orbit.evaluate) :
    (G.involutionAction s).BorelOrbit c.involution F := by
  intro b hb
  let := Inversion.locus_reduced G.σ
  obtain ⟨x,hx⟩ := G.evalT_squares b
  have hz : x = 0 := by
    apply c.tate_borel s h ht hd inj
    intro u hu t ht'
    change G.regular ((G.involutionAction s).orbitAt c.involution (G.evalT x)) _ = _
    rw [hx,map_pow,map_pow,Pi.pow_apply,hb u hu t ht',zero_pow (by decide : 2 ≠ 0)]
  exact eq_zero_of_pow_eq_zero (n := 2) (by rw [← hx,hz,map_zero])

end
end CharTwo.AffineGroup.Arc
