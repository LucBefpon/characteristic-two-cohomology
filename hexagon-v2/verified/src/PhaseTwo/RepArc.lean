import PhaseTwo.RepLie

/-!
# Restricting a competing integration line to a Levi

For a tangent vector from a Levi, equivariance forces the line to
centralize the defining torus. It lies in the identity component by
connectedness. Polynomial separation and the closed immersion lift the
whole arc, including its tangent, to the Levi. No regularity hypothesis
across distinct lines is used.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open Polynomial

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K B} {ι : L.Hom G}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem arc_connected (c : G.Arc K) : G.Connected (Set.range c.specialize) := by
  apply Hull.connected_test _ (Set.range_nonempty c.specialize)
  intro a b hz
  have h : c.family a * c.family b = 0 := Polynomial.funext fun x => by
    rw [eval_mul,← c.specialize_eval,← c.specialize_eval,eval_zero,hz _ ⟨x,rfl⟩]
  rcases mul_eq_zero.mp h with h|h
  · left
    rintro _ ⟨x,rfl⟩
    rw [c.specialize_eval,h,eval_zero]
  right
  rintro _ ⟨x,rfl⟩
  rw [c.specialize_eval,h,eval_zero]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem lift_arc (hi : ι.ClosedImmersion) (c : G.Arc K)
    (h : ∀ t : K, c.specialize t ∈ (ι.point (R := K)).range) :
    ∃ b : L.Arc K, ι.tangent b.tangent = c.tangent ∧
      ∀ t : K, ι.point (b.specialize t) = c.specialize t := by
  have hp : (⟨c.family⟩ : G.Point K[X]) ∈ (ι.point (R := K[X])).range := by
    apply (hi.points _).mpr
    intro a ha
    change c.family a = 0
    apply Polynomial.funext
    intro t
    rw [eval_zero,← c.specialize_eval]
    exact (hi.points _).mp (h t) ha
  obtain ⟨p,he⟩ := hp
  have hsp (t : K) : ι.point (Point.specializeAt t p) = c.specialize t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Hom.point_eval,Point.specializeAt_eval,Arc.specialize_eval]
    exact congrArg (fun y : G.Point K[X] => (y.eval a).eval t) he
  have h₀ : Point.specializeAt 0 p = 1 := by
    apply hi.injective
    rw [hsp,c.specialize_zero,map_one]
  have h₁ (t : K) : (Point.specializeAt t p)⁻¹ = Point.specializeAt t p := by
    apply hi.injective
    rw [map_inv,hsp,c.specialize_inv]
  refine ⟨p.toArc h₀ h₁,?_,hsp⟩
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Hom.tangent_apply,Arc.tangent_apply,Arc.tangent_apply]
  exact congrArg (fun y : G.Point K[X] => (y.eval a).coeff 1) he

omit [Algebra.FiniteType K A] in
theorem tangent_image (redL : L.Reductive) (ι : L.Hom G) (x : L.lie) :
    ι.tangent x ∈ subgroupLie (ι.point (R := K)).range := by
  intro a ha
  have hz : ι.pull a = 0 := L.separating_of_smooth redL.smooth fun g =>
    (ha _ ⟨g,rfl⟩).trans (map_zero _).symm
  rw [Hom.tangent_apply,hz,map_zero]

def IntegrationEquivariant (E : Null G → {g : G.Point K // g ^ 2 = 1}) : Prop :=
  ∀ (g : G.Point K) (x : Null G), (E (tr x g)).val = g * (E x).val * g⁻¹

def IntegrationLines (E : Null G → {g : G.Point K // g ^ 2 = 1}) : Prop :=
  ∀ x : Null G, ∃ c : G.Arc K, c.tangent = x.val ∧
    ∀ t : K, c.specialize t = (E (scale x t)).val

omit [Algebra.FiniteType K A] in
theorem levi_arc (redL : L.Reductive) (hι : IsLevi ι)
    {E : Null G → {g : G.Point K // g ^ 2 = 1}}
    (he : IntegrationEquivariant E) (ha : IntegrationLines E) (x : Null L) :
    ∃ b : L.Arc K, b.tangent = x.val ∧
      ∀ t : K, ι.point (b.specialize t) = (E (scale (lieImage ι x) t)).val := by
  obtain ⟨hi,r,T,ht⟩ := hι
  obtain ⟨c,hc,hs⟩ := ha (lieImage ι x)
  have hv : ι.tangent x.val ∈ subgroupLie (T.central ⊤) := by
    rw [← ht]
    exact tangent_image redL ι x.val
  have hsub : Set.range c.specialize ⊆
      (Subgroup.centralizer (T.τ.range : Set (G.Point K)) : Set (G.Point K)) := by
    rintro _ ⟨t,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨u,rfl⟩
    have heq : tr (scale (lieImage ι x) t) (T.τ u) = scale (lieImage ι x) t := by
      apply Subtype.ext
      change localAd (T.τ u) (t • ι.tangent x.val) = t • ι.tangent x.val
      rw [map_smul,central_ad T hv u]
    have h := he (T.τ u) (scale (lieImage ι x) t)
    rw [heq,← hs] at h
    exact mul_inv_eq_iff_eq_mul.mp h.symm
  have hr (t : K) : c.specialize t ∈ (ι.point (R := K)).range := by
    rw [ht,T.central_top]
    exact subset_neutral hsub (arc_connected c) ⟨0,c.specialize_zero⟩ ⟨t,rfl⟩
  obtain ⟨b,hb,hb'⟩ := lift_arc hi c hr
  exact ⟨b,ι.inj_tangent hi (hb.trans hc),fun t => (hb' t).trans (hs t)⟩

end PhaseTwo.Rep
