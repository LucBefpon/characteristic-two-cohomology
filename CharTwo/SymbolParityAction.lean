import CharTwo.SymbolParityCharacter

/-! # Parity on the two actual inverse Frobenius twists -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
open scoped TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)

include red in
theorem cup_parity_stable (q : ℕ) (g : G.Point K) (m : Untwist K G.H)
    (hm : m ∈ Untwist.sub (G.Hq q)) :
    (G.cupUntwist red.smooth).rep.onPoints g m ∈ Untwist.sub (G.Hq q) := by
  rw [← G.untwistGrading_nat] at hm ⊢
  exact untwistGrading_stable red.smooth q g m hm

include red in
theorem ext_parity_stable (q : ℕ) (g : G.Point K) (m : Untwist K G.FirstExt)
    (hm : m ∈ Untwist.sub (G.FirstExtq q)) :
    (G.extUntwist red.smooth).rep.onPoints g m ∈ Untwist.sub (G.FirstExtq q) := by
  rw [← G.extToCup_mem] at hm ⊢
  have he := cup_parity_stable red q g _ hm
  rw [AlgebraAction.act_rep,extToCup,(G.untwistBar red.smooth).act] at he
  rw [AlgebraAction.act_rep]
  exact he

theorem zeta_cup_tmul (q : ℕ) (z : rootsOfUnity 2 R)
    {m : Untwist K G.H} (hm : m ∈ Untwist.sub (G.Hq q)) :
    (G.cupUntwist red.smooth).rep.onTest R (d.zeta R z) (1 ⊗ₜ[K] m) =
      ((z.val ^ q : Rˣ) : R) ⊗ₜ[K] m := by
  apply d.zeta_split _ _ z _ (cup_parity_stable red q) _ hm
  intro a y hy hn hw
  exact (zeta_power z (d.cup_weight_parity red hy hn hw)).trans (zpow_natCast _ _)

theorem zeta_ext_tmul (q : ℕ) (z : rootsOfUnity 2 R)
    {m : Untwist K G.FirstExt} (hm : m ∈ Untwist.sub (G.FirstExtq q)) :
    (G.extUntwist red.smooth).rep.onTest R (d.zeta R z) (1 ⊗ₜ[K] m) =
      ((z.val ^ q : Rˣ) : R) ⊗ₜ[K] m := by
  apply d.zeta_split _ _ z _ (ext_parity_stable red q) _ hm
  intro a y hy hn hw
  exact (zeta_power z (d.ext_weight_parity red hy hn hw)).trans (zpow_natCast _ _)

theorem zeta_cup (q : ℕ) (z : rootsOfUnity 2 R) (x : R ⊗[K] ↥(Untwist.sub (G.Hq q))) :
    (G.cupUntwist red.smooth).rep.onTest R (d.zeta R z)
      ((Untwist.sub (G.Hq q)).subtype.baseChange R x) =
      ((z.val : R)^q) • (Untwist.sub (G.Hq q)).subtype.baseChange R x := by
  rw [← Units.val_pow_eq_pow_val]
  exact test_scalar _ _ _ _ (fun _ hm => d.zeta_cup_tmul red q z hm) x

theorem zeta_ext (q : ℕ) (z : rootsOfUnity 2 R) (x : R ⊗[K] ↥(Untwist.sub (G.FirstExtq q))) :
    (G.extUntwist red.smooth).rep.onTest R (d.zeta R z)
      ((Untwist.sub (G.FirstExtq q)).subtype.baseChange R x) =
      ((z.val : R)^q) • (Untwist.sub (G.FirstExtq q)).subtype.baseChange R x := by
  rw [← Units.val_pow_eq_pow_val]
  exact test_scalar _ _ _ _ (fun _ hm => d.zeta_ext_tmul red q z hm) x

end CharTwo.AffineGroup.Flag.Data
