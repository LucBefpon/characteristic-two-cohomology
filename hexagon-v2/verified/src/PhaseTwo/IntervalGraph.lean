import PhaseTwo.IntervalLabel

/-!
# The point correspondence on the group product

The residual group maps to the quotient by a central isogeny whose
pullback contains every square. This suffices to carry the entire
residual orbit closure into the prescribed ambient closure.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

variable [Algebra.FiniteType K C] {Q : AffineGroup K C} {α : M.Hom Q}
    {redM : M.Reductive} {redQ : Q.Reductive} {z : Null Q}

structure Transfer (α : M.Hom Q) : Prop where
  pts : Function.Bijective (α.point (R := K))
  squares : Local.Squares α.pull.toRingHom

omit [Algebra.FiniteType K B] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem Transfer.inv (a : Transfer α) {m : M.Point K} (h : (α.point m)^2 = 1) : m^2 = 1 :=
  a.pts.injective (by rw [map_pow,h,map_one])

omit [Algebra.FiniteType K B] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K C] in
theorem push_conj (α : M.Hom Q) (h : IsConj m m') :
    IsConj (α.point m) (α.point m') := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨α.point g,by rw [map_mul,map_mul,map_inv]⟩

omit [Algebra.FiniteType K B] in
theorem Placement.closure (h : Placement F D e n ρ) (a : Transfer α)
    (h₁ : (expPoint redQ z).val = α.point m)
    (h₂ : IsConj (expPoint red x).val (e.point m*n))
    (h₃ : On redQ z (α.point m')) : On red x (e.point m'*n) := by
  apply on_iff.mpr
  intro f hf
  obtain ⟨b,hb⟩ := times_regular e n f
  obtain ⟨c,hc⟩ := a.squares b
  have he (l : M.Point K) :
      (α.point l).eval c = ((e.point l*n).eval f)^2 := by
    rw [Hom.point_eval,show α.pull c = b^2 from hc,map_pow,hb]
  have hz : groupRestrict redQ z c = 0 := by
    rw [group_zero]
    intro g
    obtain ⟨k,rfl⟩ := a.pts.surjective g
    rw [h₁,← map_mul,← map_inv,← map_mul,he,h.along]
    have hc' := On.orbit (h₂.trans (isConj_iff.mpr ⟨e.point k,rfl⟩))
    rw [on_iff.mp hc' f hf,zero_pow (by decide : 2 ≠ 0)]
  have ht := on_iff.mp h₃ c hz
  rw [he] at ht
  exact IsNilpotent.eq_zero ⟨2,ht⟩

variable {P : Type} [CommRing P] [Algebra K P]

/-- The second coordinate of the product supplies the residual involution.
The remaining motion is by a positive Borel conjugation. -/
def Graph (F : G.Flag) (e : M.Hom G) (n : G.Point K) (α : M.Hom Q)
    (φ : G.Involutions →ₐ[K] P) (b : Q.Involutions →ₐ[K] P) : Prop :=
  ∀ v : P →ₐ[K] K, ∃ (m : M.Point K) (y : G.Point K),
    m^2 = 1 ∧ (v.comp b).comp (Inversion.restrict Q.σ) = (α.point m).eval ∧
    (v.comp φ).comp (Inversion.restrict G.σ) = y.eval ∧ UpperConj F (e.point m*n) y

omit [Algebra.FiniteType K B] in
theorem Graph.lands {φ : G.Involutions →ₐ[K] P} {b : Q.Involutions →ₐ[K] P}
    (hg : Graph F e n α φ b) (h : Placement F D e n ρ) (a : Transfer α)
    (h₁ : (expPoint redQ z).val = α.point m)
    (h₂ : IsConj (expPoint red x).val (e.point m*n))
    (v : P →ₐ[K] K) {q : GroupCoord redQ z →ₐ[K] K}
    (hv : v.comp b = q.comp (groupRes redQ z)) :
    ∃ w : GroupCoord red x →ₐ[K] K, v.comp φ = w.comp (groupRes red x) := by
  obtain ⟨m',y,_,hq,hy,hu⟩ := hg v
  rw [hv] at hq
  have hk : On redQ z (α.point m') := ⟨q,hq⟩
  have ht := h.closure a h₁ h₂ hk
  obtain ⟨g,_,rfl⟩ := hu
  obtain ⟨w,hw⟩ := ht.conj g
  refine ⟨w,AlgHom.ext fun f => ?_⟩
  obtain ⟨f,rfl⟩ := Inversion.restrict_surjective G.σ f
  exact DFunLike.congr_fun (hy.trans hw.symm) f

end
end PhaseTwo.Interval
