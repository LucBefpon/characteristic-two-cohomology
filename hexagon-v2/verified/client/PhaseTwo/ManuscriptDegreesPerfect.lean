import PhaseTwo.ManuscriptDegreesResidueDimension

/-! # Multiplication pairs complementary degrees and residue classes of weights -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

section
variable {I : Ideal (Untwist K G.H)} {N : ℤ} {f : Untwist K G.H →ₗ[K] K}

theorem pairing_le (q j : ℤ) (a b : M) (hf : ∀ x ∈ I, f x = 0)
    (h : ∀ x ∈ part red d u q a, (∀ y ∈ part red d u j b, f (x*y) = 0) → x ∈ I) :
    dimension red d u I q a ≤ dimension red d u I j b := by
  let U := part red d u q a
  let V := part red d u j b
  let := finite_part red d u q a
  let := finite_part red d u j b
  let e : U →ₗ[K] Module.Dual K V :=
    { toFun := fun x => (f.comp (LinearMap.mul K B x.val)).domRestrict V
      map_add' := fun x y => by
        ext z
        change f ((x.val+y.val)*z.val) = f (x.val*z.val) + f (y.val*z.val)
        rw [add_mul,map_add]
      map_smul' := fun c x => by
        ext z
        change f ((c • x.val)*z.val) = c • f (x.val*z.val)
        rw [smul_mul_assoc,map_smul] }
  let J := (I.restrictScalars K).comap V.subtype
  have hk : e.ker.map U.subtype = sub red d u I q a := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property,h x.val x.property (fun y hy =>
        DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (⟨y,hy⟩ : V))⟩
    intro x hx
    refine Submodule.mem_map.mpr ⟨⟨x,hx.1⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext y
    exact hf _ (I.mul_mem_right y.val hx.2)
  have hj : J.map V.subtype = sub red d u I j b := by
    rw [show J = _ from rfl,Submodule.map_comap_subtype]
    rfl
  have he : e.range ≤ J.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (J.mem_dualAnnihilator _).mpr fun y hy => hf _ (I.mul_mem_left x.val hy)
  have h₁ := e.finrank_range_add_finrank_ker
  rw [←U.finrank_map_subtype_eq e.ker,hk] at h₁
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  rw [←V.finrank_map_subtype_eq J,hj] at h₂
  have h₃ := Submodule.finrank_mono he
  unfold dimension
  dsimp only [U,V] at h₁ h₂ h₃
  omega

theorem top_only (hd : ∀ q x, q ≠ N → x ∈ G.untwistGrading.part q → f x = 0)
    (hp : ∀ x, (∀ y, f (x*y) = 0) → x ∈ I)
    {x : B} (hx : x ∈ G.untwistGrading.part N) (h₀ : f x = 0) : x ∈ I := by
  apply hp
  intro y
  obtain ⟨T,hT⟩ := G.untwistGrading.decompose y
  rw [←hT,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hy := G.untwistGrading.homogeneous j y
  by_cases he : j = 0
  · subst j
    obtain ⟨c,hc⟩ := connected _ hy
    rw [←hc,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_smul,h₀,smul_zero]
  exact hd _ _ (by omega) (G.untwistGrading.multiply hx hy)

theorem supported (hi : Stable red d u I) (hf : ∀ x ∈ I, f x = 0)
    (hd : ∀ q x, q ≠ N → x ∈ G.untwistGrading.part q → f x = 0)
    (hp : ∀ x, (∀ y, f (x*y) = 0) → x ∈ I) :
    ∃ c : M, ∀ q a, ∀ x ∈ part red d u q a, f x ≠ 0 → q = N ∧ a = c := by
  by_cases he : ∃ c, ∃ x ∈ part red d u N c, f x ≠ 0
  · obtain ⟨c,x,hx,hx'⟩ := he
    refine ⟨c,?_⟩
    intro q a y hy hy'
    have hq : q = N := Classical.byContradiction fun hn => hy' (hd q y hn hy.1)
    subst q
    refine ⟨rfl,?_⟩
    by_contra hn
    have ht : f y • x - f x • y ∈ I :=
      top_only (I := I) hd hp
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx.1) (Submodule.smul_mem _ _ hy.1))
        (by rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
    have hb := hi _ ht N c
    change pick red d u c (G.untwistGrading.proj N _) ∈ I at hb
    rw [map_sub,G.untwistGrading.fixed (Submodule.smul_mem (G.untwistGrading.part N) _ hx.1),
      G.untwistGrading.fixed (Submodule.smul_mem (G.untwistGrading.part N) _ hy.1),map_sub,map_smul,map_smul,
      pick_same red d u hx.2,pick_other red d u hy.2 (Ne.symm hn),smul_zero,sub_zero] at hb
    have hz := hf _ hb
    rw [map_smul,smul_eq_mul] at hz
    exact mul_ne_zero hy' hx' hz
  refine ⟨0,?_⟩
  intro q a x hx hx'
  by_cases hq : q = N
  · subst q
    exact (he ⟨a,x,hx,hx'⟩).elim
  exact (hx' (hd q x hq hx.1)).elim

theorem perfect (hf : ∀ x ∈ I, f x = 0) (hp : ∀ x, (∀ y, f (x*y) = 0) → x ∈ I)
    {c : M} (ht : ∀ q a, ∀ x ∈ part red d u q a, f x ≠ 0 → q = N ∧ a = c)
    (q : ℤ) (a : M) :
    dimension red d u I q a ≤ dimension red d u I (N-q) (c-a) := by
  apply pairing_le red d u _ _ _ _ hf
  intro x hx h
  apply hp
  intro y
  obtain ⟨T,hT⟩ := G.untwistGrading.decompose y
  rw [←hT,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [←(d.split (G.cupUntwist red.smooth).rep).sum_proj (G.untwistGrading.proj j y),Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hy := Rational.projected red d j i y
  have hz : (d.split (G.cupUntwist red.smooth).rep).proj i (G.untwistGrading.proj j y) ∈ part red d u j (u i) := ⟨hy.1,mem_band_of_weight red d u hy.2⟩
  by_contra hn
  obtain ⟨hj,ha⟩ := ht _ _ _ ⟨G.untwistGrading.multiply hx.1 hz.1,band_mul red d u hx.2 hz.2⟩ hn
  have hi : u i = c - a := by rw [←ha];abel
  exact hn (h _ (by rwa [show N-q=j from by omega,←hi]))
end


end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
