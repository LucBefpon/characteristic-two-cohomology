import PhaseTwo.ManuscriptLateSpKernel
import PhaseTwo.RepDEtaleEqual
import PhaseTwo.RepTowerIso

/-! # Theorem 12.6, recognition of each simply connected C component

On closed points the vector morphism carries the source onto all
symplectic bases. Its kernel on test rings is trivial. Faithful flat
descent identifies the coordinate algebras and yields the group
isomorphism.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 790000
variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : AffineGroup K B} {π : G.Hom H}
open CharTwo.OrbitOpen
variable [IsAlgClosed K]

theorem surjective_flat [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain A]
    (sep : H.separating) (hs : Function.Surjective (π.point (R := K))) :
    FaithfullyFlat π.pull.toRingHom := by
  have hi : Function.Injective π.pull := by
    intro a b h
    apply sep
    intro g
    obtain ⟨x,rfl⟩ := hs g
    exact congrArg x.eval h
  have hc : Covers π.pull (charts π.pull) := by
    rw [← Residual.map_as_orbit]
    exact orbit_cover_domain _ _ (by rw [Residual.map_as_orbit]; exact hi)
  have h : Covers (AlgHom.id K B) (charts π.pull) := by
    apply covers_of_points
    intro a
    obtain ⟨x,hx⟩ := hs ⟨a⟩
    have he : x.eval.comp π.pull = a := congrArg Point.eval hx
    have h' := hc.comp x.eval
    rw [he] at h'
    by_contra! hz
    have hk : Ideal.span (a '' charts π.pull) ≤ ⊥ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s,hg,rfl⟩
      exact hz s hg
    rw [show Ideal.span (a '' charts π.pull) = ⊤ from h'] at hk
    exact top_ne_bot (le_bot_iff.mp hk)
  let := π.pull.toAlgebra
  refine ⟨flat_of_cover hc,?_⟩
  intro M _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact h.vanish x fun s ht => chart_pure ht.2 ((map_ne_zero_iff _ hi).mpr ht.1) x hx



variable [Algebra.FiniteType K A]
theorem isomorphism [Algebra.FiniteType K B] [IsDomain A] (sep : H.separating)
    (hs : Function.Surjective (π.point (R := K)))
    (hi : ∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (π.point (R := S))) :
    Nonempty (G.Isomorphism H) := by
  have hf := surjective_flat sep hs
  have hc : Compatible π.pull (AlgHom.id K A) := by
    intro S _ _ u v he
    have h : (⟨u⟩ : G.Point S) = ⟨v⟩ := hi S (Point.ext he)
    exact congrArg Point.eval h
  obtain ⟨q,hq⟩ := Rep.compatible_descent hf (AlgHom.id K A) hc
  let := π.pull.toAlgebra
  obtain ⟨e,_⟩ := Rep.tower_iso (Hom.id G) π (fun _ _ h => h)
    (Pure.injective hf.pure) (by
      ext a
      exact ⟨fun _ => ⟨q a,DFunLike.congr_fun hq a⟩,fun _ => ⟨a,rfl⟩⟩)
  exact ⟨e⟩

variable [CharP K 2] {F : G.Flag} {d : F.Data} {n : ℕ}
theorem recognize (red : G.Reductive) (c : Chain d n) :
    Nonempty (G.Isomorphism (group K n)) := by
  let := red.domain
  let := finite K n
  obtain ⟨r,hd⟩ := root_structure K G red F d
  obtain ⟨M,he,ht⟩ := c.model red (r.rootGroups hd)
  have sep := G.separating_of_smooth red.smooth
  have hi := c.faithful_tangent red (M := M) ht sep
  apply isomorphism ((group K n).separating_of_smooth (smooth K n)) (hom_surjective he sep)
  intro R _ _
  apply injective_tests hi
  intro x hx
  exact c.torus ht sep (Rep.fixed_maximal red F.maximal fun t => commutes red hi hx (F.T.τ t)) hx
end
end PhaseTwo.ManuscriptLate.Sp
