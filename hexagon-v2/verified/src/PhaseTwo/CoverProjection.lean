import PhaseTwo.CoverFinite

/-!
# Centrality, faithful flatness and reductivity for the common cover
-/
namespace PhaseTwo.Cover
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open _root_.PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C} {W : AffineGroup K D}
    {π : Y.Hom G} {ρ : Z.Hom G} {p : W.Hom Y} {q : W.Hom Z}

theorem kernel_central (h : π.comp p = ρ.comp q) (hρ : CentralIsogeny ρ)
    (hj : ∀ {R : Type} [CommRing R] [Algebra K R] {x y : W.Point R},
      p.point x = p.point y → q.point x = q.point y → x = y)
    {R : Type} [CommRing R] [Algebra K R] (x : W.Point R) (hx : p.point x = 1) :
    x ∈ Subgroup.center (W.Point R) := by
  have e : ρ.point (q.point x) = π.point (p.point x) :=
    congrArg (fun s : W.Hom G => s.point x) h.symm
  rw [hx,map_one] at e
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply hj
  · rw [map_mul,map_mul,hx,one_mul,mul_one]
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hρ.central R _ e) _

open CharTwo.OrbitOpen
variable [CharP K 2] [IsAlgClosed K]

theorem faithful [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain B]
    (red : G.Reductive) (hs : Function.Surjective (π.point (R := K))) :
    FaithfullyFlat π.pull.toRingHom := by
  have hi : Function.Injective π.pull := by
    intro a b h
    apply G.separating_of_smooth red.smooth
    intro g
    obtain ⟨x,rfl⟩ := hs g
    exact congrArg x.eval h
  have hc : Covers π.pull (charts π.pull) := by
    rw [← Residual.map_as_orbit]
    exact orbit_cover_domain _ _ (by rw [Residual.map_as_orbit]; exact hi)
  have h : Covers (AlgHom.id K A) (charts π.pull) := by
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

theorem kill_unipotent [Algebra.FiniteType K A] (red : G.Reductive)
    (hs : Function.Surjective (π.point (R := K))) {S : Subgroup (Y.Point K)}
    (hn : S.Normal) (hu : Y.Unipotent S) {x : Y.Point K} (hx : x ∈ S) : π.point x = 1 := by
  have h : S.map π.point = ⊥ := by
    apply Residual.no_unipotent red _ (hn.map _ hs)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨n,he⟩ := hu _ hy
    exact ⟨n,by rw [← map_pow,he,map_one]⟩
  exact (Subgroup.eq_bot_iff_forall _).mp h _ ⟨x,hx,rfl⟩

attribute [local instance] tensor_finiteType
variable [Algebra.FiniteType K B] [Algebra.FiniteType K C]

theorem reductive (hy : Y.Reductive) (hz : Z.Reductive)
    (hπ : CentralIsogeny π) (hρ : CentralIsogeny ρ) :
    (Hull.scheme (component π ρ)).Reductive := by
  let := Hull.domain (component π ρ) (neutral_connected _)
  apply Residual.reductive
  intro S hn hu
  refine (Subgroup.eq_bot_iff_forall S).mpr ?_
  intro x hx
  apply joint π ρ
  · rw [map_one]
    exact kill_unipotent hy (left_surjective hy hρ) hn hu hx
  rw [map_one]
  exact kill_unipotent hz (right_surjective hz hπ) hn hu hx

theorem left_isogeny (hy : Y.Reductive) (hρ : CentralIsogeny ρ) :
    CentralIsogeny (left π ρ) := by
  let := Hull.domain (component π ρ) (neutral_connected _)
  exact ⟨left_finite hρ,faithful hy (left_surjective hy hρ),
    fun _ _ _ => kernel_central (square π ρ) hρ (fun {_} _ _ {_ _} => joint π ρ)⟩

theorem right_isogeny (hz : Z.Reductive) (hπ : CentralIsogeny π) :
    CentralIsogeny (right π ρ) := by
  let := Hull.domain (component π ρ) (neutral_connected _)
  exact ⟨right_finite hπ,faithful hz (right_surjective hz hπ),
    fun _ _ _ => kernel_central (square π ρ).symm hπ (fun {_} _ _ {_ _} h k => joint π ρ k h)⟩

end
end PhaseTwo.Cover
