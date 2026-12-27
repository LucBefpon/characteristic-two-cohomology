import PhaseTwo.ManuscriptSteinbergCenter
import PhaseTwo.SplitFieldLaurent

/-! # A principal open of regular semisimple conjugates with prescribed weight separation -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open _root_.PhaseTwo.SplitOpen _root_.PhaseTwo.SplitField
open scoped TensorProduct
namespace Rational

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem patch_dense (g : Geometry d) {b : A} {t : TorusPoints K F.rank}
    (hb : (F.T.τ t).eval b ≠ 0) (a : A)
    (ha : ∀ z ∈ conjugatePatch ⊤ F.T.τ.range b, z.eval a = 0) : a = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  apply Density.detects g
  intro y u
  let c := (conjugate y⁻¹).pull a
  let I := vanishIdeal (F.T.τ.range : Set (G.Point K))
  have hp : I.IsPrime := F.T.connected_points.prime
  have hm : b*c ∈ I := by
    intro v hv
    rw [map_mul]
    by_cases hz : v.eval b = 0
    · rw [hz,zero_mul]
    change _ * v.eval ((conjugate y⁻¹).pull a) = 0
    rw [← Hom.point_eval,conjugate_at]
    exact mul_eq_zero_of_right _ (ha _ ⟨y⁻¹,Subgroup.mem_top _,v,⟨hv,hz⟩,rfl⟩)
  have hc := (hp.mem_or_mem hm).resolve_left (fun h => hb (h _ ⟨t,rfl⟩))
  have he := hc (F.T.τ u) ⟨u,rfl⟩
  change (F.T.τ u).eval ((conjugate y⁻¹).pull a) = 0 at he
  rwa [← Hom.point_eval,conjugate_at,inv_inv] at he

theorem exists_moved (g : Geometry d) (S : Finset F.P) :
    ∃ a : A, a ≠ 0 ∧ ∀ x : G.Point K, x.eval a ≠ 0 →
      ∃ (y : G.Point K) (t : TorusPoints K F.rank),
        x = y⁻¹ * F.T.τ t * y ∧ F.T.RegularAd t ∧
          Set.InjOn (fun i => (character i t : K)) (↑S : Set F.P) := by
  obtain ⟨b,⟨u,hu⟩,hp⟩ := split_test F.T (insert 0 (d.signedRoots ∪ S))
  have hc : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  obtain ⟨R,_,_,_,z,hm,he⟩ := (conjugatePatch_parametrized hc F.T.closed b).reduced
  have hi : Function.Injective z.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact patch_dense g hu a ((he a).mp ha)
  obtain ⟨a,ha,h⟩ := _root_.PhaseTwo.SplitOpen.image z.eval hi
  refine ⟨a,ha,fun x hx => ?_⟩
  obtain ⟨f,hf⟩ := h x.eval hx
  have h' : x ∈ conjugatePatch ⊤ F.T.τ.range b := (show Point.extend f z = x from Point.ext hf) ▸ hm f
  obtain ⟨y,_,_,⟨⟨t,rfl⟩,ht⟩,hy⟩ := h'
  refine ⟨y,t,hy.symm,?_,(hp t ht).mono fun _ h =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ h)⟩
  intro i v hw hn hi' eq
  have hm := (d.mem_signedRoots i).mpr (g.support i hi' v hn hw)
  apply hi'
  apply hp t ht (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)) (Finset.mem_insert_self _ _)
  simpa only [character_zero,Units.val_one] using eq


end Rational

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
