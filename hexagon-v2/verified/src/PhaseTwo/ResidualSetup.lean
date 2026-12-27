import PhaseTwo.ResidualBalanced

/-!
# Realizing both transverse groups in the ambient group

For the inverted subtorus S of a Weyl involution, let N be the
connected centralizer of S. Conjugation by the chosen normalizer
restricts to N and splits N into the two factors used above.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

open _root_.PhaseTwo.Rep
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

variable [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem restrict_hull {L : AffineGroup K B} (f : L.Hom G) (hs : L.separating)
    (hf : ∀ x : L.Point K, f.point x ∈ H) :
    ∃! u : L.Hom (Hull.scheme H), (Hull.incl H).comp u = f := by
  have he : (Hull.incl H).ClosedImmersion := Hull.onto H
  apply he.factor
  rw [Hull.points]
  intro a ha
  apply hs
  intro x
  change x.eval (f.pull a) = _
  rw [map_zero,← Hom.point_eval]
  exact ha _ (hf x)

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem belongs (h : G.Closed (H : Set (G.Point K))) (x : (Hull.scheme H).Point K) :
    (Hull.incl H).point x ∈ H := by
  exact (show ((Hull.incl H).point (R := K)).range ≤ H from (Hull.rational H h).le) ⟨x,rfl⟩

abbrev transverse (T : G.Torus r) : Subgroup (G.Point K) := T.central ⊤

def inner (T : G.Torus r) : (Hull.scheme (transverse T)).Torus r :=
  Hull.torus (transverse T) T (T.le_central le_top)

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem inner_range (T : G.Torus r) :
    (inner T).τ.range = Hull.pre (transverse T) T.τ.range :=
  Hull.torus_range _ _ _

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem inner_central (T : G.Torus r) :
    (inner T).τ.range ≤ Subgroup.center ((Hull.scheme (transverse T)).Point K) := by
  rw [inner_range]
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Hull.point_inj
  rw [map_mul,map_mul]
  exact (swap T (belongs (central_closed T) y) hx).symm

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem normalizes_of_balanced (φ : G.Hom G)
    (hc : T.central ⊤ ≤ balanced T φ)
    (ht : T.τ.range ≤ T.central ⊤) {x : G.Point K} (hx : x ∈ T.central ⊤) :
    φ.point x ∈ T.central ⊤ := by
  have h := (T.central ⊤).mul_mem (ht (hc hx).2) ((T.central ⊤).inv_mem hx)
  rw [mul_inv_cancel_right] at h
  exact inv_mem_iff.mp h

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem restricted (φ : G.Hom G) (hc : T.central ⊤ ≤ balanced T φ) :
    ∃! θ : (Hull.scheme (transverse T)).Hom (Hull.scheme (transverse T)),
      (Hull.incl (transverse T)).comp θ = φ.comp (Hull.incl (transverse T)) := by
  apply restrict_hull _ (Hull.separating _)
  intro x
  exact normalizes_of_balanced φ hc (T.le_central le_top) (belongs (central_closed T) x)

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem split_restriction (φ : G.Hom G) (hc : T.central ⊤ ≤ balanced T φ)
    (ht : ∀ t ∈ T.τ.range, φ.point t = t⁻¹)
    {θ : (Hull.scheme (transverse T)).Hom (Hull.scheme (transverse T))}
    (he : (Hull.incl (transverse T)).comp θ = φ.comp (Hull.incl (transverse T))) :
    Factors (fixed θ) (inner T) θ := by
  let L := Hull.scheme (transverse T)
  let j := Hull.incl (transverse T)
  have hp (x : L.Point K) : j.point (θ.point x) = φ.point (j.point x) :=
    congrArg (fun f : L.Hom G => f.point x) he
  apply factors_of_norm (inner_central T)
  · rw [inner_range]
    intro t ht'
    apply Hull.point_inj (transverse T)
    rw [map_inv,hp]
    exact ht _ ht'
  rw [inner_range]
  intro x
  change j.point _ ∈ T.τ.range
  rw [map_mul,map_inv,hp]
  exact (hc (belongs (central_closed T) x)).2

theorem Anti.realize {hs : Function.Surjective π} (h : Anti F w n hs)
    (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1) :
    let T := subtorus F.T hs
    let J := transverse T
    (Hull.scheme J).Reductive ∧ IsLevi (Hull.incl J) ∧ F.T.τ.range ≤ J ∧
    ∃ θ : (Hull.scheme J).Hom (Hull.scheme J),
      (Hull.incl J).comp θ = (conjugate n).comp (Hull.incl J) ∧
      Factors (fixed θ) (inner T) θ := by
  have hc := h.commutator red d hn hi
  obtain ⟨θ,hθ,_⟩ := restricted _ hc
  exact ⟨central_reductive red d hs,central_isLevi _,torus_subcentral F.T hs,
    θ,hθ,split_restriction _ hc (fun t ht => (conjugate_at _ _).trans (h.inverse t ht)) hθ⟩

end
end PhaseTwo.Residual
