import PhaseTwo.ManuscriptLateSpinUnits

/-! # Corollaries 12.4 and 12.5, faithfulness after retaining one spin coordinate -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

include M in
theorem root_line (ha : α ≠ 0) (hx : F.T.Weight α x) (hy : F.T.Weight α y) (hn : y ≠ 0) :
    ∃ c : K, x = c • y := by
  have hs := (d.signed_roots M.red α).mpr ⟨ha,_,hn,hy⟩
  suffices ∃ z : G.lie, (∃ u : K, x = u • z) ∧ (∃ v : K, y = v • z) by
    obtain ⟨z,⟨u,rfl⟩,v,rfl⟩ := this
    have hv : v ≠ 0 := fun he => hn (by rw [he,zero_smul])
    exact ⟨u/v,by rw [smul_smul,div_mul_cancel₀ _ hv]⟩
  rcases (d.mem_signedRoots _).mp hs with h|h
  · exact ⟨_,M.lines.plus α h x hx,M.lines.plus α h y hy⟩
  exact ⟨_,M.lines.minus (-α) h x (by rwa [neg_neg]),M.lines.minus (-α) h y (by rwa [neg_neg])⟩

theorem long_detect (hx : F.T.Weight (M.c.weight a + M.c.weight b) x) (hab : a.1 ≠ b.1)
    (hp : ∀ u z, M.P x u z = 0) : x = 0 := by
  obtain ⟨y,hy,he⟩ := M.long_unit hab
  have hn : y ≠ 0 := by
    rintro rfl
    simp [P] at he
  obtain ⟨c,rfl⟩ := M.root_line (M.c.long_nonzero hab) hx hy hn
  specialize hp a b
  rw [M.P_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,he,mul_one] at hp
  rw [hp,zero_smul]

theorem short_detect (hx : F.T.Weight (M.c.weight a) x) (h : alt = false)
    (hv : ∀ u, M.v x u = 0) : x = 0 := by
  obtain ⟨y,hy,he⟩ := M.short_unit h a
  have hn : y ≠ 0 := by
    rintro rfl
    simp [v] at he
  obtain ⟨c,rfl⟩ := M.root_line (M.c.weight_ne a) hx hy hn
  specialize hv a
  rw [M.v_smul,Pi.smul_apply,smul_eq_mul,he,mul_one] at hv
  rw [hv,zero_smul]

theorem weight_detect (hx : F.T.Weight α x) (hp : ∀ u z, M.P x u z = 0)
    (hv : ∀ u, M.v x u = 0) (ht : M.t x = 0) : x = 0 := by
  by_cases h : α = 0
  · exact M.toral_detect (h ▸ hx) hp ht
  by_contra hn
  have hs := (d.signed_roots M.red α).mpr ⟨h,_,hn,hx⟩
  apply hn
  rcases (d.mem_signedRoots _).mp hs with ha|ha
  · rcases M.c.shape M.rank.support M.nd ha with ⟨a,b,hab,rfl⟩ | ⟨he,a,rfl⟩
    · exact M.long_detect hx hab hp
    exact M.short_detect hx he hv
  have hw : F.T.Weight (-(-α)) x := by rwa [neg_neg]
  rcases M.c.shape M.rank.support M.nd ha with ⟨a,b,hab,he⟩ | ⟨he,a,he'⟩
  · rw [he] at hw
    exact M.long_detect (M.opposite hw) hab hp
  rw [he'] at hw
  exact M.short_detect (M.opposite_short hw) he hv

theorem projection (d : F.Data) (f : G.lie →ₗ[K] K) (β : F.P)
    (hf : ∀ {α : F.P} {y : G.lie}, F.T.Weight α y → f y ≠ 0 → α = β)
    (hz : f x = 0) (α : F.P) : f (d.weightProj α x) = 0 := by
  by_contra hn
  obtain rfl := hf (d.weightProj_weight _ _) hn
  apply hn
  refine Eq.trans ?_ hz
  refine on_weights d (fun z => f (d.weightProj α z) = f z) ?_ ?_ x
  · intro u v hu hv
    rw [map_add,map_add,hu,hv,map_add]
  intro b u hu
  by_cases h : α = b
  · subst b; rw [d.weightProj_same hu]
  rw [d.weightProj_other h hu,map_zero]
  exact Eq.symm (by_contra fun hn => h (hf hu hn).symm)

theorem detect (hp : ∀ u z, M.P x u z = 0) (hv : ∀ u, M.v x u = 0) (ht : M.t x = 0) :
    x = 0 := by
  rw [← d.adSplit.sum_proj x]
  apply Finset.sum_eq_zero
  intro α _
  apply M.weight_detect (d.weightProj_weight α x)
  · exact fun u z => projection d (G.jetCovector (M.V.mat (mate z) u)) _
      (fun hw => M.P_weight hw (a := u) (b := z)) (hp u z) α
  · exact fun u => projection d (G.jetCovector (M.w (mate u))) _
      (fun hw => M.v_weight hw (a := u)) (hv u) α
  exact projection d M.t 0 (fun hw hn => by_contra fun h => hn (M.t_zero hw h)) ht α

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
