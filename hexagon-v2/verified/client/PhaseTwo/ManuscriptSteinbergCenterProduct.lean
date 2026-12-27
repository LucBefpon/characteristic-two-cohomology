import PhaseTwo.ManuscriptSteinbergCenterScheme
import PhaseTwo.ManuscriptEarlyFormsRootLines
import PhaseTwo.ManuscriptEarlyFormsRootTranslate

/-! # The center surjects onto the abelianization in arbitrary characteristic -/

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

open _root_.PhaseTwo.Rep _root_.PhaseTwo.Derived CharTwo.PhaseTwo.AC
open CharTwo.Symbol
namespace Center
variable [IsAlgClosed K] [Algebra.FiniteType K A] {x : G.Point R}

variable [IsDomain A]

theorem generates (g : Geometry d) (J : Subgroup (G.Point K)) (ht : F.T.τ.range ≤ J)
    (hp : ∀ a ∈ d.signedRoots, ∀ q : F.Parameter a, ∀ t, q.u t ∈ J) : J = ⊤ := by
  have hv (v : G.lie) : v ∈ velocities J := by
    obtain ⟨S,w,hw,rfl⟩ := ad_expansion F.T v
    refine Submodule.sum_mem _ fun i hi => ?_
    obtain ⟨hw,hn⟩ := hw i hi
    by_cases h0 : i = 0
    · subst i
      exact F.T.velocity ht (g.central _ hw)
    have ha := (d.mem_signedRoots _).mpr (g.support i h0 _ hn hw)
    obtain ⟨q,hq⟩ := g.lift ha hw
    simpa only [one_smul,hq] using PhaseTwo.Manuscript.Forms.Parameter.in_group q (hp i ha q) 1
  apply top_unique
  intro x _
  obtain ⟨y,hy,z,hz,he⟩ := PhaseTwo.Manuscript.Forms.translate
    (PhaseTwo.Manuscript.Forms.subgroup J) hv x
  rw [he] at hy
  exact (J.mul_mem_cancel_right hz).mp hy

theorem average_central (g : Geometry d) (k : Fin F.rank) (z : Kˣ) :
    F.T.τ (cocharacter (d.central k) z) ∈ Subgroup.center (G.Point K) := by
  let t := F.T.τ (cocharacter (d.central k) z)
  have he : Subgroup.centralizer ({t} : Set (G.Point K)) = ⊤ := by
    apply generates g
    · rintro _ ⟨s,rfl⟩
      exact Subgroup.mem_centralizer_iff.mpr (by
        rintro _ rfl
        exact ((Commute.all _ s).map F.T.τ).eq)
    intro a ha q x
    have hc : Lattice.pair a (d.central k) = 0 := by
      rcases (d.mem_signedRoots _).mp ha with h|h
      · exact d.central_root _ h k
      have hh := d.central_root _ h k
      rwa [Lattice.neg_pair,neg_eq_zero] at hh
    exact Subgroup.mem_centralizer_iff.mpr (by
      rintro _ rfl
      exact (commute_parameter q hc x z).eq)
  refine Subgroup.mem_center_iff.mpr fun b => ?_
  have hb : b ∈ Subgroup.centralizer ({t} : Set (G.Point K)) := by rw [he]; exact Subgroup.mem_top _
  exact (Subgroup.mem_centralizer_iff.mp hb t (Set.mem_singleton t)).symm

theorem torus_product (g : Geometry d) :
    F.T.τ.range ≤ _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) := by
  let H := _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K)
  let q := Group.Abelianization.of (G := G.Point K)
  have hx (k : Fin F.rank) (u : Kˣ) : F.T.τ (cocharacter (unitVector k) u) ∈ H := by
    obtain ⟨z,rfl⟩ := roots_units u (Fintype.card_pos (α := d.reflections))
    let c := F.T.τ (cocharacter (d.central k) z)
    let s := F.T.τ (cocharacter (unitVector k) (z ^ Fintype.card d.reflections))
    have h : s * c⁻¹ ∈ _root_.commutator (G.Point K) := by
      rw [← Group.Abelianization.ker_of]
      change q (s * c⁻¹) = 1
      unfold s c
      rw [map_mul,map_inv,_root_.PhaseTwo.Derived.average q d,cocharacter_pow,map_pow,map_pow,mul_inv_cancel]
    exact Subgroup.mem_sup_of_normal_right.mpr
      ⟨_,h,c,average_central g k z,inv_mul_cancel_right s c⟩
  rintro _ ⟨t,rfl⟩
  change t ∈ H.comap F.T.τ
  rw [← prod_units t]
  exact Subgroup.prod_mem _ (fun k _ => hx k (t k))


theorem product (g : Geometry d) :
    _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) = ⊤ :=
  generates g _ (torus_product g) (fun a ha q z => Subgroup.mem_sup_left
    (parameter_mem q (d.signedRoot_ne ⟨a,ha⟩) z))


end Center

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
