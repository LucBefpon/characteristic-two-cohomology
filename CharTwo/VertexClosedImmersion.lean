import CharTwo.VertexSchemeHom
import CharTwo.LocalGeometricGroup
import CharTwo.LocalRadicalReduction

/-!
# Reduced closed immersions of affine groups

A closed immersion is given by a surjective pullback of coordinate
algebras. Its point functor is exactly the zero functor of the kernel
ideal. With a reduced finite type source over an algebraically closed
field this kernel is the vanishing ideal of its rational points.
Connectedness uses the idempotent condition in the coordinate ring.
Triviality is tested on all commutative algebras.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {D : AffineGroup K B}

/-- The affine scheme has no nontrivial clopen decomposition. -/
def SchemeConnected (_G : AffineGroup K A) : Prop :=
  ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1

def TrivialScheme (G : AffineGroup K A) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S), g = 1

theorem trivial_iff_counit (G : AffineGroup K A) :
    G.TrivialScheme ↔ ∀ a, a = algebraMap K A (G.ε a) := by
  constructor
  · intro h a
    exact congrArg (fun g : G.Point A => g.eval a) (h A G.generic)
  intro h S _ _ g
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.one_eval,←g.eval.commutes]
  exact congrArg g.eval (h a)

theorem separating.trivial (hd : G.separating) (h : ∀ x : G.Point K, x = 1) :
    G.TrivialScheme := by
  apply (G.trivial_iff_counit).mpr
  intro a
  apply hd
  intro x
  rw [AlgHom.commutes,h x,Point.one_eval]

theorem GeometricallyConnected.scheme (h : G.GeometricallyConnected) : G.SchemeConnected :=
  h.idempotent

theorem SchemeConnected.geometric [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (hc : G.SchemeConnected) (s : G.Smooth) : G.GeometricallyConnected := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let := G.nontrivial_ring
  obtain ⟨C⟩ := s.cartier
  let := C.domain hc
  exact (G.separating_of_smooth s).geometric

namespace Hom
variable (f : D.Hom G)

def ClosedImmersion : Prop := Function.Surjective f.pull
def SchemeNormal : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S], (f.point (R := S)).range.Normal

theorem preimage_closed {Z : Set (G.Point K)} (h : G.Closed Z) :
    D.Closed (f.point ⁻¹' Z) := by
  intro x hx
  obtain ⟨p,hp,hn,he⟩ := h (f.point x) hx
  obtain ⟨a,ha⟩ := hp.represent
  exact ⟨fun g => p (f.point g),⟨1,fun _ => f.pull a,fun _ => 1,fun g => by
    simp only [ha,Hom.point_eval,Finset.univ_unique,Finset.sum_singleton,one_mul]⟩,
    hn,fun _ h => he _ h⟩

theorem image_connected (hc : D.Connected (Set.univ : Set (D.Point K))) :
    G.Connected ((f.point (R := K)).range : Set (G.Point K)) := by
  refine ⟨⟨1,Subgroup.one_mem _⟩,?_⟩
  intro U V hu hv he hd
  have e : (Set.univ : Set (D.Point K)) ⊆ (f.point ⁻¹' U) ∪ (f.point ⁻¹' V) :=
    fun x _ => he (show f.point x ∈ (f.point (R := K)).range from ⟨x,rfl⟩)
  have n : (Set.univ : Set (D.Point K)) ∩ (f.point ⁻¹' U) ∩ (f.point ⁻¹' V) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨_,hx⟩,hx'⟩
    have h : f.point x ∈ ((f.point (R := K)).range : Set (G.Point K)) ∩ U ∩ V :=
      ⟨⟨⟨x,rfl⟩,hx⟩,hx'⟩
    exact Set.notMem_empty _ (hd ▸ h)
  rcases hc.2 _ _ (f.preimage_closed hu) (f.preimage_closed hv) e n with h|h
  · left
    rintro _ ⟨x,rfl⟩
    exact h (Set.mem_univ x)
  right
  rintro _ ⟨x,rfl⟩
  exact h (Set.mem_univ x)

theorem ker_eq_vanish (hd : D.separating) :
    RingHom.ker f.pull.toRingHom = Hull.ideal (f.point (R := K)).range := by
  apply Ideal.ext
  intro a
  change f.pull a = 0 ↔ ∀ x ∈ (f.point (R := K)).range, x.eval a = 0
  constructor
  · rintro h _ ⟨x,rfl⟩
    rw [point_eval,h,map_zero]
  intro h
  exact hd fun x => (h _ ⟨x,rfl⟩).trans (map_zero _).symm

namespace ClosedImmersion
variable {f} (hf : f.ClosedImmersion)
include hf

theorem finite_type [Algebra.FiniteType K A] : Algebra.FiniteType K B :=
  Algebra.FiniteType.of_surjective f.pull hf

theorem injective : Function.Injective (f.point (R := S)) := by
  intro x y he
  apply Point.ext
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := hf b
  exact congrArg (fun z : G.Point S => z.eval a) he

theorem points (g : G.Point S) :
    g ∈ (f.point (R := S)).range ↔ RingHom.ker f.pull.toRingHom ≤ RingHom.ker g.eval.toRingHom := by
  constructor
  · rintro ⟨x,rfl⟩ a ha
    change (f.point x).eval a = 0
    rw [point_eval,show f.pull a = 0 from ha,map_zero]
  intro h
  exact ⟨⟨f.pull.liftOfSurjective hf g.eval h⟩,Point.ext (AlgHom.ext
    (AlgHom.liftOfSurjective_apply _ hf _ h))⟩

theorem image_closed : G.Closed ((f.point (R := K)).range : Set (G.Point K)) := by
  intro g hg
  have hn : ¬RingHom.ker f.pull.toRingHom ≤ RingHom.ker g.eval.toRingHom :=
    fun h => hg ((hf.points g).mpr h)
  obtain ⟨a,ha,he⟩ := Set.not_subset.mp hn
  refine ⟨fun x => x.eval a,⟨1,fun _ => a,fun _ => 1,fun _ => by simp⟩,he,?_⟩
  intro x hx
  exact (hf.points x).mp hx ha

theorem image_hull (hd : D.separating) :
    (f.point (R := S)).range =
      ((Hull.incl (f.point (R := K)).range).point (R := S)).range := by
  apply Subgroup.ext
  intro x
  rw [hf.points,Hull.points,f.ker_eq_vanish hd]
  rfl

theorem trivial_iff (hd : D.separating) :
    D.TrivialScheme ↔ (f.point (R := K)).range = ⊥ := by
  constructor
  · intro h
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro _ ⟨x,rfl⟩
    rw [h K x,map_one]
  intro h
  apply hd.trivial
  intro x
  apply hf.injective (S := K)
  rw [map_one]
  exact (Subgroup.eq_bot_iff_forall _).mp h _ ⟨x,rfl⟩

end ClosedImmersion
end Hom
end
end CharTwo.AffineGroup
