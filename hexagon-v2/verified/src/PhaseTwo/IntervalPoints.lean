import PhaseTwo.ChartDensity
import PhaseTwo.GroupModels
import PhaseTwo.RepMotion
import PhaseTwo.MultiplicityLocalPair
import PhaseTwo.RepOpenLabel

/-!
# Points on a passing orbit closure and its dense Borel orbit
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

def On (red : G.Reductive) (x : Null G) (n : G.Point K) : Prop :=
  ∃ p : GroupCoord red x →ₐ[K] K, p.comp (groupRestrict red x) = n.eval

theorem on_iff : On red x n ↔ ∀ a : A, groupRestrict red x a = 0 → n.eval a = 0 := by
  constructor
  · rintro ⟨p,hp⟩ a ha
    rw [← hp,AlgHom.comp_apply,ha,map_zero]
  intro h
  exact ⟨_,AlgHom.liftOfSurjective_comp _ (group_surj red x) _ (fun a => h a)⟩

theorem On.square (h : On red x n) : n^2 = 1 := by
  obtain ⟨p,hp⟩ := h
  exact (inv_lift n).mp ⟨p.comp (groupRes red x),hp.symm⟩

theorem On.orbit (h : IsConj (expPoint red x).val n) : On red x n := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  exact on_iff.mpr fun a ha => (group_zero red x a).mp ha g

theorem On.conj (h : On red x n) (g : G.Point K) : On red x (g*n*g⁻¹) := by
  apply on_iff.mpr
  intro a ha
  let b := (conjugate g⁻¹).pull a
  have he (z : G.Point K) : z.eval b = (g*z*g⁻¹).eval a := by
    rw [show b = _ from rfl,← Hom.point_eval,conjugate_point,base_inv,inv_inv]
    rfl
  rw [← he]
  apply on_iff.mp h b
  rw [group_zero] at ha ⊢
  intro t
  rw [he,show g * (t * (expPoint red x).val * t⁻¹) * g⁻¹ =
    g*t * (expPoint red x).val * (g*t)⁻¹ by group]
  exact ha _

theorem on_unique {p q : GroupCoord red x →ₐ[K] K}
    (hp : p.comp (groupRestrict red x) = n.eval)
    (hq : q.comp (groupRestrict red x) = n.eval) : p = q := by
  apply AlgHom.ext
  intro a
  obtain ⟨r,rfl⟩ := group_surj red x a
  exact DFunLike.congr_fun (hp.trans hq.symm) r

theorem on_involution {p : GroupCoord red x →ₐ[K] K}
    (hp : p.comp (groupRestrict red x) = n.eval) (hi : n^2 = 1) :
    p.comp (groupRes red x) = involutionEval n hi := by
  apply AlgHom.ext
  intro a
  obtain ⟨r,rfl⟩ := Inversion.restrict_surjective G.σ a
  exact DFunLike.congr_fun hp r

theorem open_dense (red : G.Reductive) (x : Null G) (hc : IsConj (expPoint red x).val n)
    (ho : OpenAt F n) :
    ∃ a : GroupCoord red x, a ≠ 0 ∧ ∀ w : GroupCoord red x →ₐ[K] K, w a ≠ 0 →
      ∃ b ∈ F.plus, w.comp (groupRestrict red x) = (b*n*b⁻¹).eval := by
  let := group_finite red x
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  have he : (expPoint red (tr x g)).val = n := (expPoint_equivariant red g x).trans hg
  have hdet := (paired_detects red x g (F := F) (by rwa [he])).2
  obtain ⟨a,ha,hopen⟩ := borel_orbit_open_of_detects hdet
  refine ⟨a,ha,fun w hw => ?_⟩
  obtain ⟨b,hb,rfl⟩ := hopen w hw
  refine ⟨b,hb,AlgHom.ext fun t => ?_⟩
  have h := moved_group_model red x g
  rw [groupRestrict,AlgHom.comp_apply,AlgHom.comp_apply,AlgHom.comp_apply,
    compare_pull (G.separating_of_smooth red.smooth) h.equiv h.base]
  have h₁ := groupPull_apply red (tr x g) b (Inversion.restrict G.σ t)
  have he₂ : (expPoint red (tr (tr x g) b)).val = b * n * b⁻¹ := by
    rw [← he]
    exact expPoint_equivariant red b _
  rw [atE,involutionEval_restrict,he₂] at h₁
  exact h₁

end
end PhaseTwo.Interval
