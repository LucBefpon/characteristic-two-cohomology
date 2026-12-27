import PhaseTwo.ManuscriptPicardWeights

/-!
# Extreme terms of a torus expansion

If multiplication by a regular function does not enlarge the right
support of one nonzero function, then that multiplier has weight zero.
Indeed an order separating the two supports detects any nonzero weight
by the unique highest product term.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

variable [IsAlgClosed K] {a b : A} {i j : F.P}

def rightSupport (d : F.Data) (a : A) : Finset F.P :=
  (d.rightSplit.support a).filter fun i => d.rightSplit.proj i a ≠ 0

theorem rightSupport_iff : i ∈ rightSupport d a ↔ d.rightSplit.proj i a ≠ 0 := by
  rw [rightSupport,Finset.mem_filter]
  exact and_iff_right_of_imp fun h => by
    by_contra hn
    exact h (d.rightSplit.zero_outside hn)

theorem right_sum (d : F.Data) (a : A) :
    ∑ i ∈ rightSupport d a, d.rightSplit.proj i a = a := by
  refine Eq.trans ?_ (d.rightSplit.sum_proj a)
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
  exact not_ne_iff.mp fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)

theorem right_nonempty (d : F.Data) (ha : a ≠ 0) : (rightSupport d a).Nonempty := by
  by_contra hs
  apply ha
  rw [← right_sum d a,Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty]

omit [IsAlgClosed K] in
theorem right_mul (ha : Cartier.Eigen F i a) (hb : Cartier.Eigen F j b) :
    Cartier.Eigen F (i+j) (a*b) := by
  intro t
  have h : Y.regularR (F.T.τ t) (a*b) =
      Y.regularR (F.T.τ t) a * Y.regularR (F.T.τ t) b := map_mul (Y.rightPull _) _ _
  rw [h,ha,hb,character_add,Units.val_mul,smul_mul_assoc,mul_smul_comm,mul_smul]

theorem right_fixed_mul (hb : Cartier.Eigen F 0 b) (d : F.Data) (a : A) (i : F.P) :
    d.rightSplit.proj i (b*a) = b * d.rightSplit.proj i a := by
  conv_lhs => rw [← right_sum d a,Finset.mul_sum,map_sum]
  have hm (j) : b * d.rightSplit.proj j a ∈ d.weights.eig Y.regularR j := by
    apply d.right_eig_iff.mpr
    simpa only [zero_add] using right_mul hb (d.right_eig j a)
  rw [Finset.sum_eq_single i]
  · exact d.rightSplit.proj_same (hm _)
  · exact fun j _ hj => d.rightSplit.proj_other hj.symm (hm j)
  intro hi
  rw [rightSupport_iff,not_ne_iff] at hi
  rw [hi,mul_zero,map_zero]

omit [IsAlgClosed K] in
theorem positive_order {r : ℕ} (S : Finset (Lattice r)) {b : Lattice r}
    (h : b ∈ S) (hn : b ≠ 0) : ∃ f : Lattice r → ℤ,
      (∀ x y, f (x+y) = f x + f y) ∧ Set.InjOn f (S : Set _) ∧ 0 < f b := by
  obtain ⟨η,hη⟩ := Lattice.separates (insert 0 S)
  have he : Lattice.pair b η ≠ 0 := fun he => hn (hη
    (Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _) (he.trans (zero_pair η).symm))
  have hi : Set.InjOn (fun a => Lattice.pair a η) (S : Set _) :=
    fun _ hx _ hy => hη (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
  rcases lt_or_gt_of_ne he with hp|hp
  · refine ⟨fun i => -Lattice.pair i η,fun i j => by simp only [add_pair,neg_add],?_,neg_pos.mpr hp⟩
    exact fun _ hx _ hy hh => hi hx hy (neg_injective hh)
  exact ⟨_,fun i j => add_pair i j η,hi,hp⟩

theorem highest_right [IsDomain A] (h : i ∈ rightSupport d a)
    (h' : j ∈ rightSupport d b) (hmax : ∀ k ∈ rightSupport d a, ∀ l ∈ rightSupport d b,
      k+l = i+j → k = i) : i+j ∈ rightSupport d (a*b) := by
  have he : d.rightSplit.proj (i+j) (a*b) = d.rightSplit.proj i a * d.rightSplit.proj j b := by
    conv_lhs => rw [← right_sum d a,← right_sum d b,Finset.sum_mul,map_sum]
    have hm (k l) := d.right_eig_iff.mpr (right_mul (d.right_eig k a) (d.right_eig l b))
    rw [Finset.sum_eq_single_of_mem i h]
    · rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem j h']
      · exact d.rightSplit.proj_same (hm _ _)
      intro l _ hl
      exact d.rightSplit.proj_other (fun he => hl (add_left_cancel he.symm)) (hm _ _)
    intro k hk hne
    rw [Finset.mul_sum,map_sum]
    exact Finset.sum_eq_zero fun l hl => d.rightSplit.proj_other
      (fun h => hne (hmax k hk l hl h.symm)) (hm _ _)
  rw [rightSupport_iff,he]
  exact mul_ne_zero (rightSupport_iff.mp h) (rightSupport_iff.mp h')

theorem support_zero [IsDomain A] (ha : a ≠ 0)
    (hs : rightSupport d (b*a) ⊆ rightSupport d a) : Cartier.Eigen F 0 b := by
  have h (j) (hj : j ∈ rightSupport d b) : j = 0 := by
    by_contra hz
    obtain ⟨f,hf,hi,hp⟩ := positive_order (rightSupport d b ∪ rightSupport d a)
      (Finset.mem_union_left _ hj) hz
    obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image (rightSupport d b) f ⟨j,hj⟩
    obtain ⟨l,hl,hl'⟩ := Finset.exists_max_image (rightSupport d a) f (right_nonempty d ha)
    have hm : k+l ∈ rightSupport d (b*a) := by
      refine highest_right hk hl fun u hu v hv he => ?_
      apply hi (Finset.mem_union_left _ hu) (Finset.mem_union_left _ hk)
      have h₁ := hk' u hu
      have h₂ := hl' v hv
      have h₃ := congrArg f he
      rw [hf,hf] at h₃
      omega
    have h₁ := hk' j hj
    have h₂ := hl' _ (hs hm)
    rw [hf] at h₂
    omega
  apply d.right_eig_iff.mp
  rw [← right_sum d b]
  exact Submodule.sum_mem _ fun j hj => by rw [h j hj]; exact d.rightSplit.weight_proj _ _

theorem support_rigid [IsDomain A] (ha : d.rightSplit.proj i a ≠ 0)
    (hs : rightSupport d (b*a) ⊆ rightSupport d a)
    (he : d.rightSplit.proj i (b*a) = d.rightSplit.proj i a) : b = 1 := by
  have hn : a ≠ 0 := fun h => ha (by rw [h,map_zero])
  rw [right_fixed_mul (support_zero hn hs)] at he
  exact mul_right_cancel₀ ha (he.trans (one_mul _).symm)

end PhaseTwo.ManuscriptPicard
