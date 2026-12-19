import CharTwo.LocalRootDimension
import CharTwo.SymbolConeOrbit

/-!
# The root-point reduction of the off-origin proposition

A geometrically injective family of the required dimension inside the
Borel orbit supplies the lower bound, without any assumption that the
orbit map is separable. The torus puts a distinguished root vector on
the closure. Moving a root to a commuting position and using the plane
through that vector puts every other root point on the same component.
The full cone and Borel density follow from dimension and specialization.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Local
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag}
    [CharP K 2] [Algebra.FiniteType K A]

/-- A family with distinct geometric images inside the Borel orbit.
The coordinate ring of the family can be a polynomial localization. -/
structure BorelChart (d : F.Data) (x : G.lie) (B : Type) [CommRing B] [Algebra K B] where
  poly : G.Q →ₐ[K] B
  points : ∀ p : B →ₐ[K] K, ∃ u ∈ F.U, ∃ t ∈ F.T.τ.range,
    p.comp poly = G.model.atVector ((conjugate (t*u)).tangent x)
  injective : PointInjective poly
  dimension : ↑d.D ≤ ringKrullDim B

variable [IsAlgClosed K] {d : F.Data} {x : G.lie} {v : F.P → G.lie}

namespace BorelChart
variable (C : d.BorelChart x B) [IsReduced B] [Algebra.FiniteType K B]

theorem vanishes (p : G.Q) (h : ∀ u ∈ F.U, ∀ t ∈ F.T.τ.range,
    G.model.atVector ((conjugate (t*u)).tangent x) p = 0) : C.poly p = 0 := by
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ _).mp
  intro b _
  obtain ⟨u,hu,t,ht,he⟩ := C.points b
  exact (DFunLike.congr_fun he p).trans (h u hu t ht)

variable [IsReduced A] (hx : G.rsq x = 0)

theorem kernel : RingHom.ker (orbitFamily x hx).poly.toRingHom ≤ RingHom.ker C.poly.toRingHom := by
  intro p hp
  apply C.vanishes p
  intro u _ t _
  have h := (orbitFamily_vanish x hx p).mp hp (t*u)⁻¹
  rwa [localAd,inv_inv] at h

include C hx in
theorem lower : ↑d.D ≤ ringKrullDim ↥(localOrbit (G := G) x).range :=
  C.dimension.trans ((orbitFamily x hx).lower C.injective (C.kernel hx))

include C in
theorem dense [IsDomain A] (hf : (orbitFamily x hx).Full)
    (hd : ringKrullDim G.polyD.H = ↑d.D) : Arc.DenseBorel d.weights x := by
  intro p hp
  exact hf.dense C.injective (C.kernel hx) (hd.le.trans C.dimension) (C.vanishes p hp)

end BorelChart

/-- Any root vector may be moved to commute with the selected vector.
For a long root this follows by moving it to a multiple of the selected
vector. A short root is moved to the same sign as the highest root. -/
def CommutingPositions (F : G.Flag) (f : G.lie) : Prop :=
  ∀ y : G.lie, F.T.RootVector y → ∃ g : G.Point K, G.model.ad f (localAd g y) = 0

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem CascadeVector.root {a : F.P} (h : d.CascadeVector x v)
    (ha : a ∈ d.cascade) (hn : v a ≠ 0) : F.T.RootVector (v a) :=
  ⟨hn,-a,neg_ne_zero.mpr (((d.positive a).mp (d.recursion.subset ha)).1),h.weight a ha⟩

variable [IsDomain A]

theorem all_roots {s : G.Smooth} {a : F.P} (h : d.CascadeVector x v) (hx : G.rsq x = 0)
    (ha : a ∈ d.cascade) (hn : v a ≠ 0)
    (hc : CommutingPositions F (v a)) (hb : F.T.RootBounds s d.D)
    (hd : ↑d.D ≤ ringKrullDim ↥(localOrbit (G := G) x).range)
    (y : G.lie) (hy : G.rsq y = 0) (hr : F.T.RootVector y) :
    LiesOn (orbitFamily x hx) y hy := by
  obtain ⟨hf,hl⟩ := h.lies hx ha
  obtain ⟨g,hg⟩ := hc y hr
  have hg' : G.rsq (localAd g y) = 0 := by rw [localAd_sq,hy,map_zero]
  have hl' := hl.commuting (hb (v a) hf (h.root ha hn)) hd hg' hg
  have he : localAd g⁻¹ (localAd g y) = y := by rw [← localAd_mul,inv_mul_cancel,localAd_one]
  have h' := orbitFamily_move x hx hg' hl' g⁻¹ (by rw [he,hy])
  rw [LiesOn.iff] at h' ⊢
  rwa [he] at h'

/-- The cone-domain, orbit-density and dimension conclusions together
with the local input to the vertex argument. -/
structure Offzero (d : F.Data) (x : G.lie) : Prop where
  cone : IsDomain G.Cone
  dense : Arc.DenseBorel d.weights x
  reduced : G.OffOrigin
  dimension : ringKrullDim G.H = ↑d.D
  poly_dimension : ringKrullDim G.polyD.H = ↑d.D
  cone_dimension : ringKrullDim G.Cone = ↑d.D

theorem offzero [IsReduced B] [Algebra.FiniteType K B] {s : G.Smooth} {a : F.P}
    (h : d.CascadeVector x v) (hx : G.rsq x = 0)
    (ha : a ∈ d.cascade) (hn : v a ≠ 0)
    (ht : F.T.SelfCentralizing) (hc : CommutingPositions F (v a))
    (hb : F.T.RootBounds s d.D) (C : d.BorelChart x B) : d.Offzero x := by
  have hl := C.lower hx
  have hr := all_roots h hx ha hn hc hb hl
  obtain ⟨hf,ho,hcone,hd⟩ := Torus.offzero ht hb hl hr
    ⟨v a,(h.lies hx ha).choose,h.root ha hn⟩
  exact ⟨hcone,C.dense hx hf hd,ho,
    G.comparison.toRingEquiv.ringKrullDim.trans hd,hd,G.polyD.eval_dimension.symm.trans hd⟩

end
end CharTwo.AffineGroup.Flag.Data
