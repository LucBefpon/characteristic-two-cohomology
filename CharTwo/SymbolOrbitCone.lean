import CharTwo.SymbolConePoints
import CharTwo.SymbolOrbitLimit

/-!
# A closed projective orbit

In a nonempty projective closed invariant subset, a minimal such
subset is a single projective orbit. We intersect the two dense
parametrized cones after excluding the zero scalar.
-/
namespace CharTwo.Projective
open Symbol Polynomial AffineGroup AffineGroup.Flag
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A}
    {π : Action K (G.Point K) V} {x y : V}

def scaled (π : Action K (G.Point K) V) (x : V) (u : A[X] →ₐ[K] K) : V :=
  (u X) • π ⟨u.comp CAlgHom⟩ x

theorem scaled_family (reg : RegularCoefficients π) (x : V) : Family (scaled π x) := by
  intro e
  obtain ⟨a,ha⟩ := reg e x
  refine ⟨X*C a,fun u => ?_⟩
  rw [map_mul,scaled,map_smul,smul_eq_mul,← ha]
  rfl

theorem scaled_range (π : Action K (G.Point K) V) (x : V) :
    Set.range (scaled π x) = orbit π x := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,_,rfl⟩
  rintro ⟨g,c,rfl⟩
  let u := eval₂AlgHom g.eval c (fun _ => Commute.all _ _)
  have hu : u X = c := by rw [show u = _ from rfl,eval₂AlgHom_apply,eval₂_X]
  have hv : (⟨u.comp CAlgHom⟩ : G.Point K) = g := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change u (C a) = g.eval a
    rw [show u = _ from rfl,eval₂AlgHom_apply,eval₂_C]
    rfl
  exact ⟨u,by rw [scaled,hu,hv]⟩

theorem orbit_of_common (π : Action K (G.Point K) V) (g h : G.Point K)
    {c b : K} (hc : c ≠ 0) (he : c • π g y = b • π h x) : InOrbit π x y := by
  refine ⟨g⁻¹*h,c⁻¹*b,?_⟩
  rw [map_mul,mul_apply_eq_comp,mul_smul,← map_smul,← he,map_smul,inv_smul_smul₀ hc,
    ← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]

theorem orbit_of_vanish [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
    (reg : RegularCoefficients π) (h : vanish K (orbit π y) = vanish K (orbit π x)) :
    InOrbit π x y := by
  let : Algebra.FiniteType K A[X] := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A A[X])
  obtain ⟨u,v,hu,he⟩ := (scaled_family reg y).common (scaled_family reg x)
    (by rwa [scaled_range,scaled_range]) X_ne_zero
  exact orbit_of_common π ⟨u.comp CAlgHom⟩ ⟨v.comp CAlgHom⟩ hu (b := v X) he

theorem orbit_limit_eval (h : OrbitLimit π x y) (f : pol K V) :
    ∃ p : K[X], p.eval 0 = f.val y ∧ ∀ z : Kˣ, ∃ v ∈ orbit π x, p.eval (z : K) = f.val v := by
  obtain ⟨g,c,hg⟩ := h
  suffices ∃ p : K[X], p.eval 0 = f.val y ∧
      ∀ z : Kˣ, p.eval (z : K) = f.val (c z • π (g z) x) by
    obtain ⟨p,hp,he⟩ := this
    exact ⟨p,hp,fun z => ⟨_,⟨g z,c z,rfl⟩,he z⟩⟩
  obtain ⟨f,hf⟩ := f
  change f ∈ Algebra.adjoin K _ at hf
  change ∃ p : K[X], p.eval 0 = f y ∧ ∀ z : Kˣ, p.eval (z : K) = f (c z • π (g z) x)
  induction hf using Algebra.adjoin_induction with
  | mem _ h' =>
    obtain ⟨e,rfl⟩ := h'
    obtain ⟨p,hp,he⟩ := hg e
    exact ⟨p,hp,fun z => by simp only [he,map_smul,smul_eq_mul]⟩
  | algebraMap a => exact ⟨C a,eval_C,fun _ => eval_C⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    exact ⟨p+q,by rw [eval_add,hp,hq,Pi.add_apply],fun _ => by rw [eval_add,ep,eq,Pi.add_apply]⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    exact ⟨p*q,by rw [eval_mul,hp,hq,Pi.mul_apply],fun _ => by rw [eval_mul,ep,eq,Pi.mul_apply]⟩

theorem Cone.limit [Infinite K] {D : Set V} (h : Cone π D) (hx : x ∈ D)
    (hl : OrbitLimit π x y) : y ∈ D := by
  apply h.closed
  intro f hf
  obtain ⟨p,hp,he⟩ := orbit_limit_eval hl f
  have hz : p = 0 := by
    apply poly_units_ext
    intro z
    obtain ⟨_,⟨g,c,rfl⟩,hz⟩ := he z
    rw [hz,mem_vanish.mp hf _ (h.stable g c x hx),eval_zero]
  rw [← hp,hz,eval_zero]

theorem Cone.closed_orbit [IsAlgClosed K] [IsDomain A] [Algebra.FiniteType K A]
    [Module.Finite K V] {D : Set V} (h : Cone π D) (reg : RegularCoefficients π) :
    ∃ E ⊆ D, Cone π E ∧ ∀ x ∈ E, x ≠ 0 → ∀ y ∈ E, y ≠ 0 → InOrbit π x y := by
  obtain ⟨E,hE,hc,hm⟩ := h.minimal
  exact ⟨E,hE,hc,fun _ hx hn _ hy hk => orbit_of_vanish reg
    ((hm _ hy hk).trans (hm _ hx hn).symm)⟩

end
end CharTwo.Projective
