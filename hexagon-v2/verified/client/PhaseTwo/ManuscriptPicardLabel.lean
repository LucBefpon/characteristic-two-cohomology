import PhaseTwo.ManuscriptPicardLabelFormula
import PhaseTwo.ManuscriptPicardLabelTests

/-!
# Corollary 10.3 with a prescribed downstairs open label

Fix the ambient flag, its positive system and a simply connected cover
of the derived group. A single flag and character restriction upstairs
work for every paired orbit and every representative of its open cell.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Derived _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 180000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {F : Y.Flag} {H : G.Flag} {d : H.Data}

open _root_.PhaseTwo.Residual

namespace Labels

structure Compatible (ρ : Y.Hom (Der G)) (d : H.Data) (q : F.Data)
    (j : H.P →ₗ[ℤ] F.P) : Prop extends Aligned ρ F H where
  restricts : Placed H j (project ρ) F.T
  points : ∀ (R : Type) [CommRing R] [Algebra K R] (t : Fin F.rank → Rˣ),
    (project ρ).point (F.T.splitMap.hom R t) = H.T.splitMap.hom R (pushUnits R (torusDual j) t)
  above : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Y.Point R),
    x ∈ (F.T.splitMap.hom R).range ↔ (project ρ).point x ∈ (H.T.splitMap.hom R).range
  positive : d.roots.image j = q.roots
  injective : Set.InjOn j (d.roots : Set H.P)
  sum : j (∑ a ∈ d.roots, a) = ∑ b ∈ q.roots, b

variable {q : F.Data} {j : H.P →ₗ[ℤ] F.P}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] [CharP K 2] in
/-- Every choice of maximal torus over the specified one gives this
same subgroup on all test algebras. -/
theorem Compatible.torus_eq (h : Compatible ρ d q j) {r : ℕ} (T : Y.Torus r)
    (ht : T.Maximal) (he : ∀ x ∈ T.τ.range, (project ρ).point x ∈ H.T.τ.range)
    (R : Type) [CommRing R] [Algebra K R] :
    (T.splitMap.hom R).range = (F.T.splitMap.hom R).range := by
  have hr := ht F.T (fun x hx => (h.torus x).mpr (he x hx))
  exact Subgroup.ext fun x => by rw [torus_points_iff,torus_points_iff,hr]

theorem compatible (red : G.Reductive) (hρ : SchemeCover ρ) (d : H.Data) :
    ∃ (F : Y.Flag) (q : F.Data) (j : H.P →ₗ[ℤ] F.P), Compatible ρ d q j := by
  obtain ⟨b⟩ := hρ.based red d
  obtain ⟨F,_,h⟩ := flags red hρ b
  obtain ⟨q⟩ := F.data_exists hρ.reductive
  obtain ⟨j,hj,_⟩ := h.pull
  obtain ⟨hr,hi,hs⟩ := h.roots red hρ hj d q
  exact ⟨F,q,j,h,hj,fun _ _ _ => pull_test hj,fun _ _ _ => h.preimage_test hρ,hr,hi,hs⟩

end Labels

open Labels

theorem corollary10_3_label (red : G.Reductive) (hρ : SchemeCover ρ) (d : H.Data) :
    ∃ (F : Y.Flag) (q : F.Data) (j : H.P →ₗ[ℤ] F.P),
      Compatible ρ d q j ∧ PicFull red ρ ∧ ∀ x : Null G,
        (∃ (y : G.Point K) (w : H.P ≃ₗ[ℤ] H.P),
          H.Implements y w.toLinearMap ∧ OpenCell H (expPoint red x).val y) ∧
        ∀ (y : G.Point K) (w : H.P ≃ₗ[ℤ] H.P),
          H.Implements y w.toLinearMap → OpenCell H (expPoint red x).val y →
            Formula red x ρ q j w := by
  obtain ⟨F,q,j,h⟩ := compatible red hρ d
  refine ⟨F,q,j,h,Full.pic (full red hρ q),fun x => ⟨?_,fun _ _ =>
    h.toAligned.picard red hρ h.restricts d q x⟩⟩
  obtain ⟨y,hc,_,ho,w,hy,_⟩ := exists_open_normalizer red d _ (expPoint red x).property
  refine ⟨y,w,hy,1,H.plus.one_mem,1,H.plus.one_mem,?_⟩
  rw [one_mul,mul_one]
  exact ⟨hc,ho⟩

end PhaseTwo.ManuscriptPicard
