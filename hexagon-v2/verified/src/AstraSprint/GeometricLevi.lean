import ExtensionA204.SplittingUpgrades

noncomputable section
namespace CharTwo.AstraSprint

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.ConstantRees CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.SplittingUpgrades
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K A B : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-! A geometric Levi is a closed embedding with image, over an algebraic
closure, the centralizer of a torus. No infinitesimal condition is imposed.
Both source and target will be assumed smooth connected reductive. -/

def TorusCentralizer (ι : L.Hom G) : Prop :=
  ∃ (r : ℕ) (S : G.Torus r),
    (ι.point (R := K)).range = Subgroup.centralizer (S.τ.range : Set (G.Point K))

structure GeometricLevi (ι : L.Hom G) : Prop where
  closed : Function.Surjective ι.pull
  image : TorusCentralizer (ι.scalarExtension (AlgebraicClosure K))

variable {ι : L.Hom G}

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem closed_base_change (hi : Function.Surjective ι.pull) (E : Type) [Field E] [Algebra K E] :
    Function.Surjective (ι.scalarExtension E).pull := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul c a =>
    obtain ⟨b,rfl⟩ := hi a
    exact ⟨c ⊗ₜ[K] b, ι.scalarExtension_pull E c b⟩
  | add a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y, map_add _ _ _⟩

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem tangent_of_closed_image (hi : Function.Surjective ι.pull)
    {v : G.lie} (hv : v ∈ subgroupLie (ι.point (R := K)).range) :
    ∃ w : L.lie, ι.tangent w = v := by
  obtain ⟨s,hs⟩ := ι.pull.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hi)
  let u := Dual.ofLin L (v.val.lin.comp s)
  have hu (a : B) : u.lin (ι.pull a) = v.val.lin a := by
    change v.val.lin (s (ι.pull a)) = _
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hv
    rintro _ ⟨x,rfl⟩
    have hsec : ι.pull (s (ι.pull a)) = ι.pull a := LinearMap.congr_fun hs (ι.pull a)
    rw [Hom.point_eval,map_sub,hsec,sub_self,map_zero]
  have hder : u ∈ L.lie := by
    intro a b
    obtain ⟨x,rfl⟩ := hi a
    obtain ⟨y,rfl⟩ := hi b
    rw [← map_mul, hu, hu, hu, Hom.counit, Hom.counit]
    exact v.property x y
  exact ⟨⟨u,hder⟩, Subtype.ext (Dual.ext hu)⟩

section ClosedField
variable [IsAlgClosed K]

omit [Algebra.FiniteType K A] in
theorem TorusCentralizer.fixed_space (h : TorusCentralizer ι)
    (hi : Function.Surjective ι.pull) (red : G.Reductive) :
    ∃ S : Set (L.Point K), (∀ s ∈ S, ∀ g : L.Point K, s * g = g * s) ∧
      ∀ v : G.lie, (∀ s ∈ S, localAd (ι.point s) v = v) → ∃ w : L.lie, ι.tangent w = v := by
  obtain ⟨r,T,hT⟩ := h
  have hinj : Function.Injective (ι.point (R := K)) := by
    intro x y he
    apply Point.ext
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := hi a
    rw [← Hom.point_eval, ← Hom.point_eval, he]
  refine ⟨{s | ι.point s ∈ T.τ.range}, ?_, ?_⟩
  · intro s hs g
    have hg : ι.point g ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)) := by
      rw [← hT]
      exact ⟨g,rfl⟩
    apply hinj
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hg _ hs
  intro v hv
  apply tangent_of_closed_image hi
  rw [hT]
  apply lie_mono (T.central_commutes ⊤)
  have hc : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  apply (T.central_lie hc (red.connected K) le_top).mpr
  constructor
  · intro a ha
    have ha0 : a = 0 := G.separating_of_smooth red.smooth fun g => by
      rw [ha g (Subgroup.mem_top _),map_zero]
    rw [ha0,map_zero]
  intro t
  rw [Lattice.character_zero, Units.val_one, one_smul]
  have ht : T.τ t ∈ (ι.point (R := K)).range := by
    rw [hT]
    exact T.central_commutes ⊤ (T.le_central le_top ⟨t,rfl⟩)
  obtain ⟨s,hs⟩ := ht
  rw [← hs]
  exact hv s (show ι.point s ∈ T.τ.range from ⟨t, hs.symm⟩)

end ClosedField

theorem GeometricLevi.splitting (h : GeometricLevi ι)
    {redL : L.Reductive} {redG : G.Reductive}
    {φL : L.FirstExt ≃ₐ[K] L.T} {φG : G.FirstExt ≃ₐ[K] G.T}
    (hφL : IsSplitting L redL φL) (hφG : IsSplitting G redG φG)
    (x : G.FirstExt) :
    ι.pullT (φG x) = φL (ι.pullExt x) := by
  have hi := closed_base_change h.closed (AlgebraicClosure K)
  obtain ⟨S, hs, hv⟩ := h.image.fixed_space hi (redG.extendField (AlgebraicClosure K))
  exact splitting_commutes_levi_general redL redG ι
    ((ι.scalarExtension (AlgebraicClosure K)).inj_tangent hi) S hs hv hφL hφG x

theorem GeometricLevi.splitting_perfect [PerfectField K] (h : GeometricLevi ι)
    (redL : L.Reductive) (redG : G.Reductive) (x : G.FirstExt) :
    ι.pullT (canonicalSplittingPerfect redG x) = canonicalSplittingPerfect redL (ι.pullExt x) :=
  h.splitting (canonicalSplittingPerfect_spec redL) (canonicalSplittingPerfect_spec redG) x

end CharTwo.AstraSprint
end

