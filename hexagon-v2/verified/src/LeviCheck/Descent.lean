import LeviCheck.Leading
import LeviCheck.Canonical

/-!
# Descent of prescribed leading coefficients

The linear map used here is the positive trace after multiplication by
a normalized splitting section on the ambient flag variety. It has square
image on the doubled inducing weight, including in nonsimply connected
root data. Passing to a square root recovers the specified leading term.
-/
namespace LeviCheck
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {L : AffineGroup K A} {G : AffineGroup K B} {F : L.Flag} {d : F.Data}
  {J : G.Flag} {b : J.Data}

theorem along_points (Y : G.AlgebraAction B) (ι : L.Hom G) (g : L.Point K) (x : B) :
    (Y.alongHom ι).rep.onPoints g x = Y.rep.onPoints (ι.point g) x := by
  rw [AlgebraAction.act_rep, AlgebraAction.act_rep, AlgebraAction.act,
    AlgebraAction.alongHom_point, AlgebraAction.act]
  have e : ι.point (base B g) = base B (ι.point g) :=
    Point.ext (AlgHom.ext fun _ => rfl)
  rw [e]

theorem along_left (ι : L.Hom G) (g : L.Point K) (x : B) :
    (G.leftRegular.alongHom ι).rep.onPoints g x = G.regularL (ι.point g) x := by
  rw [along_points, G.leftRegular_points]

section
variable [CharP K 2] [Infinite K] [Nontrivial B] {X : L.AlgebraAction B}
  {p : d.RootGroups} {D : Submodule K B} {T : B →ₗ[K] B}

/-- A doubled pure leading term descends. Coefficients at all other
weights of equal or greater height are controlled in the same argument. -/
theorem CanonicalTrace.descend (c : CanonicalTrace X p D T) (gen : Generates p)
    (sep : G.separating) {μ : F.P} {r : A} {x y v : B} (hv : v ∈ d.weight X.rep μ)
    (hx : x ∈ D) (hy : y^2 = T x)
    (h : Leading d X.rep (μ+μ) (v^2) (r^2) x) : Leading d X.rep μ v r y := by
  refine ⟨hv, fun g i hi => ?_⟩
  change d.height μ - 1 < d.height i at hi
  have he : (d.split X.rep).proj i (X.rep.onPoints g y) =
      g⁻¹.eval r • (d.split X.rep).proj i v := by
    apply sep
    intro w
    let s := d.split X.rep
    let f := w.eval.toLinearMap.comp (s.proj (i+i))
    let f₀ := w.eval.toLinearMap.comp (s.proj i)
    have hff (z : B) : f (z^2) = (f₀ z)^2 := by
      change w.eval (s.proj (i+i) (z^2)) = (w.eval (s.proj i z))^2
      rw [proj_square, map_pow]
    let a₀ := w.eval (s.proj i v) • L.σ r
    have ha (l : L.Point K) : l.eval a₀ = w.eval (l⁻¹.eval r • s.proj i v) := by
      rw [show a₀ = _ from rfl, map_smul, ← Point.inv_eval, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm]
    have he' (l : L.Point K) : f (T (X.rep.onPoints l x)) = (l.eval a₀)^2 := by
      change w.eval (s.proj (i+i) (T (X.rep.onPoints l x))) = _
      rw [← s.natural s T c.torus, h.eq l (by rw [d.height_add, d.height_add]; omega),
        proj_square, map_pow, ← smul_pow, c.fixes, map_pow, ha]
    have e := c.propagate gen hx f f₀ hff a₀ he' g
    rw [← hy, act_square, hff, ha, ← frobenius_def, ← frobenius_def] at e
    exact frobenius_inj K 2 e
  rw [map_sub, map_smul, he, sub_self]

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

/-- If a simple subgroup acts affinely on z, the error in moving past
the trace has a square coefficient independent of the parameter. -/
theorem rootTrace_of_affine (red : G.Reductive) (ι : L.Hom G)
    (q : b.SectionData) (hs : q.parameters.RootSpaces) (hc : J.T.SelfCentralizing)
    {z : B} (hz : z ∈ b.inducedSpace b.rootSum) {α : F.P} (u : F.Parameter α)
    (hu : ∃ w : B, ∀ t, G.regularL (ι.point (u.u t)) z = z + t • w)
    (lam : J.P) :
    RootTrace (G.leftRegular.alongHom ι) (b.inducedSpace (lam+lam))
      (q.parameters.traceOp.comp (LinearMap.mulLeft K z)) u := by
  obtain ⟨w, hw⟩ := hu
  have hw' : w ∈ b.inducedSpace b.rootSum := by
    have h := b.inducedSpace_stable _ (ι.point (u.u 1)) _ hz
    rw [hw, one_smul] at h
    exact (Submodule.add_mem_iff_right _ hz).mp h
  intro x hx
  obtain ⟨y, _, hy⟩ := hs.trace_root hc q.separates red.smooth (inducedSpace_mul hw' hx)
  refine ⟨y, fun t => ?_⟩
  simp only [along_left, LinearMap.comp_apply, LinearMap.mulLeft_apply, hy,
    ← q.parameters.trace_left q.separates, ← map_smul, ← map_add]
  let g := ι.point (u.u t)
  have hg : g*g = 1 := by
    rw [show g = _ from rfl, ← map_mul, ← u.add, CharTwo.add_self_eq_zero, u.zero, map_one]
  have he : G.regularL g (z + t • w) = z := by
    rw [← hw, ← mul_apply_eq_comp, ← map_mul, hg, map_one, one_apply_eq_self]
  have hm : G.regularL g (z*x + t • (w*x)) = z * G.regularL g x := by
    rw [← smul_mul_assoc, ← add_mul]
    change Arc.leftPull g _ = _
    rw [map_mul, ← G.regularL_apply, he]
    rfl
  exact congrArg q.parameters.traceOp hm.symm

/-- Compatibility of a pair of flags needed by the trace proof. -/
def RootPlacement (ι : L.Hom G) (p : d.RootGroups) (r : b.RootGroups) : Prop :=
  (∀ t, ι.point (F.T.τ t) ∈ J.T.τ.range) ∧
  ∀ (a : F.P) (ha : a ∈ d.roots), a ∈ simpleRoots d.roots →
    ∃ (β : J.P) (hb : β ∈ b.roots), β ∈ simpleRoots b.roots ∧
      ∃ c c' : K, ∀ t : K,
        ι.point ((p.root a ha).plus.u t) = (r.root β hb).plus.u (c*t) ∧
        ι.point ((p.root a ha).minus.u t) = (r.root β hb).minus.u (c'*t)

/-- A single map on the coordinate algebra works for all inducing weights. -/
theorem trace_for_placement (red : G.Reductive) (ι : L.Hom G) (p : d.RootGroups)
    (q : b.SectionData) (hs : q.parameters.RootSpaces) (hc : J.T.SelfCentralizing)
    (hr : b.NoDouble) (place : RootPlacement ι p q.parameters) :
    ∃ T : B →ₗ[K] B, ∀ lam : J.P,
      CanonicalTrace (G.leftRegular.alongHom ι) p (b.inducedSpace (lam+lam)) T ∧
      ∀ x ∈ b.inducedSpace (lam+lam), ∃ y ∈ b.inducedSpace lam, y^2 = T x := by
  obtain ⟨z, hz, ht, hw, ha⟩ := Canonical.exists_canonical red b q hs hr hc
  let T := q.parameters.traceOp.comp (LinearMap.mulLeft K z)
  refine ⟨T, fun lam => ?_⟩
  have hsq (x : B) (hx : x ∈ b.inducedSpace (lam+lam)) :
      ∃ y ∈ b.inducedSpace lam, y^2 = T x :=
    hs.trace_root hc q.separates red.smooth (inducedSpace_mul hz hx)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hsq⟩
  · intro g x hx
    rw [along_left]
    exact b.inducedSpace_stable _ _ _ hx
  · intro x hx
    obtain ⟨y, _, hy⟩ := hsq x hx
    exact ⟨y, hy⟩
  · intro y
    change q.parameters.traceOp (z * y^2) = _
    rw [mul_comm, q.parameters.trace_semi, ht, mul_one]
  · rintro _ ⟨t, rfl⟩ x
    rw [along_left, along_left]
    obtain ⟨s, he⟩ := place.1 t
    have hfix : G.regularL (J.T.τ s) z = z := by
      have h : G.regularL (J.T.τ s) z = J.T.χ 0 (J.T.τ s) • z := hw _ ⟨s,rfl⟩
      rwa [J.T.χ_apply, Lattice.character_zero, Units.val_one, one_smul] at h
    change q.parameters.traceOp (z * G.regularL _ x) =
      G.regularL _ (q.parameters.traceOp (z*x))
    rw [← he, ← q.parameters.trace_left q.separates,
      show G.regularL (J.T.τ s) (z*x) = G.regularL (J.T.τ s) z * G.regularL (J.T.τ s) x
        from map_mul (Arc.leftPull _) _ _, hfix]
  · intro a h hsimple
    obtain ⟨β, hb, hb', c, c', he⟩ := place.2 a h hsimple
    obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := ha β hb hb'
    constructor
    · apply rootTrace_of_affine red ι q hs hc hz
      exact ⟨c • w, fun t => by rw [(he t).1, hw, mul_comm, mul_smul]⟩
    · apply rootTrace_of_affine red ι q hs hc hz
      exact ⟨c' • w', fun t => by rw [(he t).2, hw', mul_comm, mul_smul]⟩

end
end LeviCheck
