import PhaseTwo.CanonicalDegrees

/-!
# Truncating the scalar coefficients of cycles

Each cycle agrees in cohomology with its own truncation to finitely
many basis coordinates. The primitive from the homotopy preserves
support. Projecting its difference from its truncation to one internal
degree restores homogeneity. The augmentation is handled separately.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}

def cut (t : Finset (Scalar.Idx K L)) (n : ℕ) (x : I L S n) : I L S n :=
  ∑ i ∈ t, Scalar.basis K L i • up h n (down h ((Scalar.basis K L).coord i) n x)

theorem cut_sub (t : Finset (Scalar.Idx K L)) (n : ℕ) (x y : I L S n) :
    cut h t n (x-y) = cut h t n x - cut h t n y := by
  unfold cut
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_sub,map_sub,smul_sub]

theorem cut_d (t : Finset (Scalar.Idx K L)) (n : ℕ) (x : I L S n) :
    cut h t (n+1) (differential L S n x) = differential L S n (cut h t n x) := by
  unfold cut
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [down_d,up_d]
  exact ((differential L S n).restrictScalars L).map_smul _ _ |>.symm

variable {h} (p : Compatible h U V)
include p

theorem Compatible.cut_degree (t : Finset (Scalar.Idx K L)) {x : I L S n}
    (hx : x ∈ homogeneous V n j) : cut h t n x ∈ homogeneous V n j :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (p.up_degree (p.down_degree _ hx))

theorem Compatible.cut_torsion (t : Finset (Scalar.Idx K L)) {x : I L S n}
    (hx : x ∈ torsion V n) : cut h t n x ∈ torsion V n :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (p.up_torsion (p.down_torsion _ hx))

variable [CharP L 2] [IsNoetherianRing R]

theorem Compatible.truncate (T : Internal V) (x : cycles V n j) :
    ∃ t : Finset (Scalar.Idx K L), ∃ y ∈ incoming V n j,
      differential L S n y = x.val - cut h t (n+1) x.val := by
  obtain ⟨⟨hx,ht⟩,hz⟩ := (mem_cycles V).mp x.property
  cases n with
  | zero =>
    have hf : x.val ∈ finitePart h 1 := by
      obtain ⟨v,hv⟩ := (Canonical.exact L S 0).ge (show x.val ∈ (differential L S 1).ker from hz)
      rw [← hv]
      exact finite_d h 0 v (finite_zero h v)
    obtain ⟨t,hc⟩ := (finite_iff h).mp hf
    exact ⟨t,0,Submodule.zero_mem _,by rw [map_zero,show cut h t 1 x.val = _ from hc,sub_self]⟩
  | succ n =>
    let _ := under (L := L) e (n+1)
    let _ := under (L := L) e (n+2)
    obtain ⟨k,hk⟩ := finite_homotopy h (n+1)
    have hv : k x.val ∈ torsion V (n+1) := by
      obtain ⟨m,hm⟩ := ht
      have hb := p.killed_iff.mp hm
      refine ⟨m,p.killed_iff.mpr fun a ha => ?_⟩
      have he : a • x.val = 0 := hb a ha
      change a • k x.val = 0
      rw [← map_smul,he,map_zero]
    obtain ⟨t,hc⟩ := (finite_iff h).mp (hk _ hz)
    let y := k x.val - cut h t (n+1) (k x.val)
    have hy : y ∈ torsion V (n+1) := Submodule.sub_mem _ hv (p.cut_torsion t hv)
    have he : differential L S (n+1) y = x.val - cut h t (n+2) x.val := by
      change cut h t (n+2) (x.val - differential L S (n+1) (k x.val)) = _ at hc
      rw [cut_sub,cut_d] at hc
      unfold y
      rw [map_sub]
      rw [sub_eq_iff_eq_add]
      have hr := congrArg (fun a => x.val - a) hc.symm
      rwa [sub_sub_cancel,sub_sub_eq_add_sub,add_sub_right_comm] at hr
    refine ⟨t,proj T (n+1) j y,?_,?_⟩
    · rw [incoming_succ]
      exact proj_supported T j hy
    rw [← proj_d,he]
    exact proj_fixed T (Submodule.sub_mem _ hx (p.cut_degree t hx))

end
end PhaseTwo.CanonicalField
