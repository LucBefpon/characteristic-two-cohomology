import CharTwo.CentralFlags
import CharTwo.VertexOrbitCascade
import CharTwo.VertexMatrixConeDerivative
import CharTwo.SymbolIndexSimple
import CharTwo.Main

/-!
# Root, coroot, and cascade transport along a central isogeny

For a central isogeny `π : L → G` between connected reductive affine groups over an
algebraically closed field `K` of characteristic two, we transport:
- the Lie-algebra kernel centrality (`ker(dπ)` is central in `Dist(L)`, lies in
  `Lie(T_L)`, and has trivial restricted-square intersection),
- the positive root system `dG.roots.image w = dL.roots`, coroots, and reflections,
- the Kostant cascade `dG.cascade.image w = dL.cascade`, and
- compatible cascade parameters `rL` on `L` and `rG` on `G` satisfying
  `rG.n = π(rL.n)` and `rG.X = dπ(rL.X)`.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice CharTwo.Symbol.Jets
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

private theorem pair_dualMap {r m : ℕ} (f : Lattice r →ₗ[ℤ] Lattice m)
    (x : Lattice r) (v : Lattice m) :
    Lattice.pair x (dualMap f v) = Lattice.pair (f x) v := by
  conv_rhs => rw [← sum_unit x, map_sum]
  simp only [Lattice.pair, dualMap, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem trunc_two_ext {S : Type} [CommRing S] [Algebra K S] {u v : Trunc S 2}
    (h0 : DualTest.origin K S u = DualTest.origin K S v)
    (h1 : DualTest.slope K S u = DualTest.slope K S v) : u = v := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) 2 u
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) 2 v
  rw [DualTest.origin_cut, DualTest.origin_cut] at h0
  rw [DualTest.slope_cut, DualTest.slope_cut] at h1
  apply cut_eq_iff.mpr
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub]
  rcases Nat.lt_succ_iff.mp hd with rfl | h0'
  · exact sub_eq_zero.mpr h1
  · rcases Nat.eq_zero_of_le_zero h0' with rfl
    exact sub_eq_zero.mpr h0

section TangentKernel
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G}

/-- The differential of a group homomorphism intertwines `localAd` on smooth domains. -/
theorem Hom.tangent_localAd [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (sL : L.Smooth) (π : L.Hom G) (g : L.Point K) (v : L.lie) :
    localAd (π.point g) (π.tangent v) = π.tangent (localAd g v) := by
  apply Subtype.ext
  apply Dual.ext
  intro b
  rw [localAd, localAd, Hom.tangent_apply, Hom.tangent_apply, Hom.tangent_apply, Hom.tangent_apply]
  apply congrArg v.val.lin
  apply L.separating_of_smooth sL
  intro y
  rw [← Hom.point_eval, ← Hom.point_eval, ← Hom.point_eval, ← Hom.point_eval,
    conjugate_at, conjugate_at, map_mul, map_mul, map_inv, map_inv]

/-- First-order dual-number point over `K[ε]/(ε²)` associated to a Lie algebra vector. -/
private def liePoint (L : AffineGroup K A) (z : L.lie) : L.Point (Trunc K 2) :=
  DualTest.point (G := L) (S := K) (v := z.val.lin) (by
    intro a b
    have h := (L.mem_lie z.val).mp z.property a b
    simpa [Point.one_eval, Algebra.smul_def, mul_comm] using h)

private theorem liePoint_origin (L : AffineGroup K A) (z : L.lie) (a : A) :
    DualTest.origin K K ((liePoint L z).eval a) = L.ε a := by
  have h := congrArg (fun p : L.Point K => p.eval a) (DualTest.point_origin (G := L) (S := K)
    (v := z.val.lin) (by
      intro x y
      have hz := (L.mem_lie z.val).mp z.property x y
      simpa [Point.one_eval, Algebra.smul_def, mul_comm] using hz))
  simpa [liePoint, Point.extend_eval, Point.one_eval] using h

private theorem liePoint_slope (L : AffineGroup K A) (z : L.lie) (a : A) :
    DualTest.slope K K ((liePoint L z).eval a) = z.val.lin a := by
  have h := LinearMap.congr_fun (DualTest.point_slope (G := L) (S := K)
    (v := z.val.lin) (by
      intro x y
      have hz := (L.mem_lie z.val).mp z.property x y
      simpa [Point.one_eval, Algebra.smul_def, mul_comm] using hz)) a
  simpa [liePoint] using h

private theorem liePoint_ker (π : L.Hom G) {z : L.lie} (hz : π.tangent z = 0) :
    π.point (liePoint L z) = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  have hzb : z.val.lin (π.pull b) = 0 := by
    have := congrArg (fun v : G.lie => v.val.lin b) hz
    simpa [Hom.tangent_apply] using this
  apply trunc_two_ext (K := K)
  · rw [Hom.point_eval, liePoint_origin, Point.one_eval, AlgHom.commutes, π.counit b]
    rfl
  · rw [Hom.point_eval, liePoint_slope, hzb, Point.one_eval]
    change (0 : K) = DualTest.slope K K (DualTest.constant K K (G.ε b))
    rw [DualTest.slope_constant]

namespace CentralIsogeny
variable (hπ : CentralIsogeny π)
include hπ

/-- Any vector in `ker(dπ)` is fixed by the adjoint action of `L(K)`. -/
theorem tangent_ker_localAd {z : L.lie} (hz : π.tangent z = 0) (g : L.Point K) :
    localAd g z = z := by
  have hc : liePoint L z ∈ Subgroup.center (L.Point (Trunc K 2)) :=
    hπ.central (Trunc K 2) (liePoint L z) (liePoint_ker π hz)
  have hconj : (conjugate g⁻¹).point (liePoint L z) = liePoint L z := by
    rw [conjugate_point, base_inv, inv_inv]
    have hcomm := Subgroup.mem_center_iff.mp hc (base (Trunc K 2) g)
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  apply Subtype.ext
  apply Dual.ext
  intro a
  have he : ((conjugate g⁻¹).point (liePoint L z)).eval a = (liePoint L z).eval a :=
    congrArg (fun p : L.Point (Trunc K 2) => p.eval a) hconj
  rw [Hom.point_eval] at he
  have hs := congrArg (DualTest.slope K K) he
  rw [liePoint_slope, liePoint_slope] at hs
  exact hs

/-- Any vector in `ker(dπ)` has weight `0` for every torus of `L`. -/
theorem tangent_ker_weight_zero {r : ℕ} (T : L.Torus r) {z : L.lie} (hz : π.tangent z = 0) :
    T.Weight 0 z := by
  intro t
  rw [hπ.tangent_ker_localAd hz, character_zero, Units.val_one, one_smul]

/-- Every vector in `ker(dπ)` commutes with `L.lie` in the distribution algebra `L.Dual`. -/
theorem tangent_ker_comm {z : L.lie} (hz : π.tangent z = 0) (x : L.lie) :
    x.val * z.val = z.val * x.val := by
  let S := Trunc K 2
  let pz : L.Point (Trunc S 2) := Point.extend (DualTest.constant K S) (liePoint L z)
  have hpz_ker : π.point pz = 1 := by
    change Point.extend (DualTest.constant K S) (π.point (liePoint L z)) = 1
    rw [liePoint_ker π hz, map_one]
  have hpz_center : pz ∈ Subgroup.center (L.Point (Trunc S 2)) :=
    hπ.central (Trunc S 2) pz hpz_ker
  let vx : A →ₗ[K] S := (DualTest.constant K K).toLinearMap.comp x.val.lin
  have hvx : DerivesAt (1 : L.Point S) vx := by
    intro a b
    have h := (L.mem_lie x.val).mp x.property a b
    change DualTest.constant K K (x.val.lin (a * b)) = _
    rw [h, map_add, map_mul, map_mul]
    simp only [Point.one_eval, vx, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    change _ = DualTest.constant K K (L.ε a) * DualTest.constant K K (x.val.lin b) +
      DualTest.constant K K (L.ε b) * DualTest.constant K K (x.val.lin a)
    rw [mul_comm (DualTest.constant K K (L.ε b))]
  let px : L.Point (Trunc S 2) := DualTest.point hvx
  have hcomm : px * pz = pz * px := Subgroup.mem_center_iff.mp hpz_center px
  have hslope_left (a : A) :
      DualTest.slope K K (DualTest.slope K S ((px * pz).eval a)) = (x.val * z.val).lin a := by
    rw [Point.mul_eval, Dual.mul_apply]
    induction (L.Δ a) using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a₁ a₂ =>
      simp only [Algebra.TensorProduct.productMap_apply_tmul, pair_tmul, DualTest.slope_mul]
      have h1 : DualTest.slope K S (pz.eval a₂) = 0 := by
        change DualTest.slope K S (DualTest.constant K S ((liePoint L z).eval a₂)) = 0
        exact DualTest.slope_constant _
      have h2 : DualTest.origin K S (pz.eval a₂) = (liePoint L z).eval a₂ := by
        change DualTest.origin K S (DualTest.constant K S ((liePoint L z).eval a₂)) = _
        exact DualTest.origin_constant _
      have h3 : DualTest.slope K S (px.eval a₁) = DualTest.constant K K (x.val.lin a₁) :=
        LinearMap.congr_fun (DualTest.point_slope hvx) a₁
      rw [h1, mul_zero, zero_add, h2, h3, DualTest.slope_mul,
        DualTest.origin_constant, DualTest.slope_constant, mul_zero, zero_add,
        liePoint_slope]
  have hslope_right (a : A) :
      DualTest.slope K K (DualTest.slope K S ((pz * px).eval a)) = (z.val * x.val).lin a := by
    rw [Point.mul_eval, Dual.mul_apply]
    induction (L.Δ a) using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a₁ a₂ =>
      simp only [Algebra.TensorProduct.productMap_apply_tmul, pair_tmul, DualTest.slope_mul]
      have h1 : DualTest.slope K S (pz.eval a₁) = 0 := by
        change DualTest.slope K S (DualTest.constant K S ((liePoint L z).eval a₁)) = 0
        exact DualTest.slope_constant _
      have h2 : DualTest.origin K S (pz.eval a₁) = (liePoint L z).eval a₁ := by
        change DualTest.origin K S (DualTest.constant K S ((liePoint L z).eval a₁)) = _
        exact DualTest.origin_constant _
      have h3 : DualTest.slope K S (px.eval a₂) = DualTest.constant K K (x.val.lin a₂) :=
        LinearMap.congr_fun (DualTest.point_slope hvx) a₂
      rw [h1, mul_zero, add_zero, h2, h3, DualTest.slope_mul,
        DualTest.origin_constant, DualTest.slope_constant, mul_zero, zero_add,
        liePoint_slope, mul_comm]
  apply Dual.ext
  intro a
  rw [← hslope_left a, ← hslope_right a, hcomm]

/-- Adding a vector in `ker(dπ)` acts additively on the restricted square in characteristic two. -/
theorem tangent_ker_rsq_add [CharP K 2] {z : L.lie} (hz : π.tangent z = 0) (x : L.lie) :
    L.rsq (x + z) = L.rsq x + L.rsq z := by
  apply Subtype.ext
  change (x.val + z.val) * (x.val + z.val) = x.val * x.val + z.val * z.val
  rw [add_mul, mul_add, mul_add, hπ.tangent_ker_comm hz x]
  have h2 : z.val * x.val + z.val * x.val = 0 := by
    apply Dual.ext
    intro a
    change (z.val * x.val).lin a + (z.val * x.val).lin a = 0
    exact CharTwo.add_self_eq_zero _
  calc
    x.val * x.val + z.val * x.val + (z.val * x.val + z.val * z.val)
        = x.val * x.val + (z.val * x.val + z.val * x.val) + z.val * z.val := by abel
    _ = x.val * x.val + z.val * z.val := by rw [h2, add_zero]

/-- Any vector in `ker(dπ)` lies in the Lie algebra of every maximal torus of `L`. -/
theorem tangent_ker_in_torus [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (redL : L.Reductive) {r : ℕ} (T : L.Torus r) (ht : T.Maximal)
    {z : L.lie} (hz : π.tangent z = 0) : z ∈ subgroupLie T.τ.range :=
  T.self_of_maximal redL ht z (hπ.tangent_ker_weight_zero T hz)

/-- In characteristic two, `ker(dπ)` meets the restricted-square nullcone only at `0`. -/
theorem tangent_ker_rsq_zero [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (redL : L.Reductive) {z : L.lie} (hz : π.tangent z = 0) (hsq : L.rsq z = 0) : z = 0 := by
  obtain ⟨F⟩ := flag_existence K L redL
  exact F.T.tangent_sq_zero (hπ.tangent_ker_in_torus redL F.T F.maximal hz) hsq

/-- Any nonzero tangent vector of nonzero weight for a torus has nonzero image under `dπ`. -/
theorem tangent_ne_zero_of_weight [Infinite K] {r : ℕ} {T : L.Torus r} {a : Lattice r}
    (ha : a ≠ 0) {v : L.lie} (hv : v ≠ 0) (hw : T.Weight a v) : π.tangent v ≠ 0 := by
  intro hz
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) ha
  have h1 : localAd (T.τ t) v = (character a t : K) • v := hw t
  have h2 : localAd (T.τ t) v = (1 : K) • v := by rw [hπ.tangent_ker_localAd hz, one_smul]
  have h3 : (character a t : K) = 1 := smul_left_injective K hv (h1.symm.trans h2)
  exact ht (by rw [character_zero]; exact Units.ext h3)

end CentralIsogeny
end TangentKernel

section RootTransport
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G} (hπ : CentralIsogeny π)
include hπ

namespace CentralIsogeny

/-- Pushing a polynomial root parameter forward along `π`. -/
def pushParameter (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag)
    {b : (hπ.pushFlag redL redG F).P}
    (p : F.Parameter (hπ.characterPull redL redG F b)) :
    (hπ.pushFlag redL redG F).Parameter b where
  u x := π.point (p.u x)
  zero := by rw [p.zero, map_one]
  add x y := by rw [p.add, map_mul]
  regular f := by
    obtain ⟨P, hP⟩ := p.regular (π.pull f)
    exact ⟨P, fun x => (hP x).trans (Hom.point_eval π _ f).symm⟩
  scales t x := by
    obtain ⟨s, rfl⟩ := hπ.characterPull_surjective_points redL redG F t
    rw [← hπ.characterPull_spec redL redG F s, ← map_inv, ← map_mul, ← map_mul,
      p.scales s x, character_pull]

/-- Pushing a negative-root polynomial parameter forward along `π` without casts. -/
def pushParameterNeg (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag)
    {b : (hπ.pushFlag redL redG F).P}
    (p : F.Parameter (-(hπ.characterPull redL redG F b))) :
    (hπ.pushFlag redL redG F).Parameter (-b) where
  u x := π.point (p.u x)
  zero := by rw [p.zero, map_one]
  add x y := by rw [p.add, map_mul]
  regular f := by
    obtain ⟨P, hP⟩ := p.regular (π.pull f)
    exact ⟨P, fun x => (hP x).trans (Hom.point_eval π _ f).symm⟩
  scales t x := by
    obtain ⟨s, rfl⟩ := hπ.characterPull_surjective_points redL redG F t
    rw [← hπ.characterPull_spec redL redG F s, ← map_inv, ← map_mul, ← map_mul,
      p.scales s x, character_neg, character_neg, character_pull]

theorem pushParameter_vector (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag)
    {b : (hπ.pushFlag redL redG F).P}
    (p : F.Parameter (hπ.characterPull redL redG F b)) :
    (hπ.pushParameter redL redG F p).vector = π.tangent p.vector := by
  let q := hπ.pushParameter redL redG F p
  apply Subtype.ext
  apply Dual.ext
  intro f
  rw [Flag.Parameter.vector_apply, Hom.tangent_apply, Flag.Parameter.vector_apply]
  have hpoly : q.path.eval f = p.path.eval (π.pull f) := by
    apply Polynomial.funext
    intro x
    change (Point.specializeAt x q.path).eval f = (Point.specializeAt x p.path).eval (π.pull f)
    rw [q.path_at, p.path_at]
    exact Hom.point_eval π _ f
  rw [hpoly]

theorem pushParameterNeg_vector (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag)
    {b : (hπ.pushFlag redL redG F).P}
    (p : F.Parameter (-(hπ.characterPull redL redG F b))) :
    (hπ.pushParameterNeg redL redG F p).vector = π.tangent p.vector := by
  let q := hπ.pushParameterNeg redL redG F p
  apply Subtype.ext
  apply Dual.ext
  intro f
  rw [Flag.Parameter.vector_apply, Hom.tangent_apply, Flag.Parameter.vector_apply]
  have hpoly : q.path.eval f = p.path.eval (π.pull f) := by
    apply Polynomial.funext
    intro x
    change (Point.specializeAt x q.path).eval f = (Point.specializeAt x p.path).eval (π.pull f)
    rw [q.path_at, p.path_at]
    exact Hom.point_eval π _ f
  rw [hpoly]

/-- Every positive root of `F` is the pullback of a positive root of `pushFlag F`. -/
theorem root_image_forward (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    {a : F.P} (ha : a ∈ dL.roots) :
    ∃ b ∈ dG.roots, hπ.characterPull redL redG F b = a := by
  let FG := hπ.pushFlag redL redG F
  let w := hπ.characterPull redL redG F
  obtain ⟨ha0, v, hvB, hv0, hvw⟩ := (dL.positive a).mp ha
  let v' := π.tangent v
  have hv'0 : v' ≠ 0 := hπ.tangent_ne_zero_of_weight ha0 hv0 hvw
  have hv'B : v' ∈ subgroupLie FG.plus := by
    intro f hf
    apply hvB
    intro g hg
    change g.eval (π.pull f) = 0
    rw [← Hom.point_eval]
    exact hf (π.point g) ⟨g, hg, rfl⟩
  have hline : FG.T.τ.range ≤ Projective.line G.localAction v' := by
    rw [hπ.pushFlag_torus redL redG F]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨(character a t : K), ?_⟩
    change localAd (π.point (F.T.τ t)) (π.tangent v) = (character a t : K) • π.tangent v
    rw [π.tangent_localAd redL.smooth, localAd, hvw t, map_smul]
  obtain ⟨b, hbw⟩ := FG.T.line_eigen FG.T.ad_split hv'0 hline
  have hwb : w b = a := by
    by_contra hne
    obtain ⟨t, ht⟩ := Lattice.separate (K := K) hne
    have h1 := hbw (pullPoints K w t)
    rw [← hπ.characterPull_spec redL redG F t] at h1
    have h2 : localAd (π.point (F.T.τ t)) v' = (character a t : K) • v' := by
      change localAd (π.point (F.T.τ t)) (π.tangent v) = (character a t : K) • π.tangent v
      rw [π.tangent_localAd redL.smooth, localAd, hvw t, map_smul]
    have h3 : (character b (pullPoints K w t) : K) = (character a t : K) :=
      smul_left_injective K hv'0 (h1.symm.trans h2)
    rw [character_pull] at h3
    exact ht (Units.ext h3)
  have hb0 : b ≠ 0 := fun h0 => ha0 (by rw [← hwb, h0, map_zero])
  exact ⟨b, (dG.positive b).mpr ⟨hb0, v', hv'B, hv'0, hbw⟩, hwb⟩

/-- Coroots match via `dualMap w` whenever `w b` is a positive root of `L`. -/
theorem coroot_push (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    {b : (hπ.pushFlag redL redG F).P} (hb : b ∈ dG.roots)
    (hwb : hπ.characterPull redL redG F b ∈ dL.roots) :
    dG.coroot b = dualMap (hπ.characterPull redL redG F) (dL.coroot (hπ.characterPull redL redG F b)) := by
  let FG := hπ.pushFlag redL redG F
  let w := hπ.characterPull redL redG F
  have hcL : F.Coroot (w b) (dL.coroot (w b)) := dL.reflection (w b) hwb
  have hcG : FG.Coroot b (dualMap w (dL.coroot (w b))) := by
    refine ⟨?_, ?_⟩
    · rw [pair_dualMap]
      exact hcL.1
    · obtain ⟨nL, hnL⟩ := hcL.2
      refine ⟨π.point nL, fun u => ?_⟩
      obtain ⟨t, rfl⟩ := hπ.characterPull_surjective_points redL redG F u
      rw [← hπ.characterPull_spec redL redG F t, ← map_inv, ← map_mul, ← map_mul,
        hnL t, hπ.characterPull_spec redL redG F, map_mul, map_inv, pull_cochar,
        character_pull]
  exact (dG.reflection b hb).unique hcG

theorem pair_push (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    {b : (hπ.pushFlag redL redG F).P} (hb : b ∈ dG.roots)
    (hwb : hπ.characterPull redL redG F b ∈ dL.roots) (x : (hπ.pushFlag redL redG F).P) :
    Lattice.pair x (dG.coroot b) =
      Lattice.pair (hπ.characterPull redL redG F x) (dL.coroot (hπ.characterPull redL redG F b)) := by
  rw [hπ.coroot_push redL redG dL dG hb hwb, pair_dualMap]

theorem reflection_push (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    {b : (hπ.pushFlag redL redG F).P} (hb : b ∈ dG.roots)
    (hwb : hπ.characterPull redL redG F b ∈ dL.roots) (x : (hπ.pushFlag redL redG F).P) :
    hπ.characterPull redL redG F (dG.rootReflection b x) =
      dL.rootReflection (hπ.characterPull redL redG F b) (hπ.characterPull redL redG F x) := by
  rw [dG.reflection_apply, dL.reflection_apply, map_sub, map_zsmul,
    hπ.pair_push redL redG dL dG hb hwb x]

/-- Every simple positive root of `pushFlag F` pulls back to a positive root of `F`. -/
theorem simple_root_pull (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    {c : (hπ.pushFlag redL redG F).P} (hc : c ∈ Flag.Data.simpleRoots dG.roots) :
    hπ.characterPull redL redG F c ∈ dL.roots := by
  let FG := hπ.pushFlag redL redG F
  let w := hπ.characterPull redL redG F
  have hcG : c ∈ dG.roots := (Flag.Data.mem_simpleRoots.mp hc).1
  by_contra hnot
  have : IsDomain A := redL.domain
  have : IsDomain B := redG.domain
  obtain ⟨rankL, hrL⟩ := root_structure K L redL F dL
  obtain ⟨rankG, hrG⟩ := root_structure K G redG FG dG
  let rL := rankL.rootGroups hrL
  have spacesL := rankL.spaces hrL
  let rG := rankG.rootGroups hrG
  have spacesG := rankG.spaces hrG
  let q := rG.root c hcG
  obtain ⟨nL, hnL⟩ := hπ.point_surjective q.n
  -- Lifting torus conjugation by `q.n` to `nL` on `F.T`.
  have hnorm (t : TorusPoints K F.rank) :
      ∃ t' : TorusPoints K F.rank,
        nL⁻¹ * F.T.τ t * nL = F.T.τ t' ∧
        ∀ x : FG.P, character (w (dG.rootReflection c x)) t = character (w x) t' := by
    obtain ⟨v, hv, hch⟩ := q.implements (pullPoints K w t)
    obtain ⟨s, hs⟩ := hπ.characterPull_surjective_points redL redG F v
    have hker : π.point ((F.T.τ s)⁻¹ * (nL⁻¹ * F.T.τ t * nL)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, hnL,
        hπ.characterPull_spec redL redG F s, hπ.characterPull_spec redL redG F t,
        hs, hv, inv_mul_cancel]
    have hcT : (F.T.τ s)⁻¹ * (nL⁻¹ * F.T.τ t * nL) ∈ F.T.τ.range :=
      center_le_torus redL F.T F.maximal (hπ.central K _ hker)
    obtain ⟨z, hz⟩ := hcT
    refine ⟨s * z, ?_, fun x => ?_⟩
    · rw [map_mul, hz, mul_inv_cancel_left]
    · have hπz : π.point (F.T.τ z) = 1 := by
        rw [hz]
        exact hker
      have hpull : pullPoints K w (s * z) = v := by
        apply FG.T.injective
        rw [← hπ.characterPull_spec redL redG F, map_mul, map_mul, hπz, mul_one,
          hπ.characterPull_spec redL redG F, hs]
      calc
        character (w (dG.rootReflection c x)) t
            = character (dG.rootReflection c x) (pullPoints K w t) := (character_pull _ _ _).symm
        _ = character x v := hch x
        _ = character x (pullPoints K w (s * z)) := by rw [hpull]
        _ = character (w x) (s * z) := character_pull _ _ _
  -- Every positive root subgroup of `L` is conjugated by `nL` into `F.U`.
  have hconj_gen (a : F.P) (ha : a ∈ dL.roots) (x : K) :
      nL * (rL.root a ha).plus.u x * nL⁻¹ ∈ F.T.rising dL.twiceRho := by
    obtain ⟨b, hbG, hwb⟩ := hπ.root_image_forward redL redG dL dG ha
    have hne : c ≠ b := fun e => hnot (e ▸ hwb ▸ ha)
    have hb'G : dG.rootReflection c b ∈ dG.roots :=
      spacesG.support.simple_reflects hrG hc hbG hne
    let a' : F.P := w (dG.rootReflection c b)
    let p : F.Parameter a := (rL.root a ha).plus
    let p' : F.Parameter a' :=
      { u := fun y => nL * p.u y * nL⁻¹
        zero := by rw [p.zero, mul_one, mul_inv_cancel]
        add := fun y₁ y₂ => by
          rw [p.add]
          simp only [mul_assoc, inv_mul_cancel_left]
        regular := fun f => by
          obtain ⟨P, hP⟩ := p.regular ((conjugate nL⁻¹).pull f)
          refine ⟨P, fun y => (hP y).trans ?_⟩
          rw [← Hom.point_eval, conjugate_at, inv_inv]
        scales := fun t y => by
          obtain ⟨t', ht', hch⟩ := hnorm t
          have hconj_t : F.T.τ t * nL = nL * F.T.τ t' := by
            rw [← ht']
            simp only [mul_assoc, mul_inv_cancel_left]
          have hconj_inv : nL⁻¹ * (F.T.τ t)⁻¹ = (F.T.τ t')⁻¹ * nL⁻¹ := by
            have := congrArg Inv.inv hconj_t
            simpa [mul_inv_rev, mul_assoc] using this
          have hchar : character a t' = character a' t := by
            rw [← hwb, ← hch b]
          calc
            F.T.τ t * (nL * p.u y * nL⁻¹) * (F.T.τ t)⁻¹
                = (F.T.τ t * nL) * p.u y * (nL⁻¹ * (F.T.τ t)⁻¹) := by simp only [mul_assoc]
            _ = nL * (F.T.τ t' * p.u y * (F.T.τ t')⁻¹) * nL⁻¹ := by
                rw [hconj_t, hconj_inv]; simp only [mul_assoc]
            _ = nL * p.u ((character a t' : K) * y) * nL⁻¹ := by rw [p.scales]
            _ = nL * p.u ((character a' t : K) * y) * nL⁻¹ := by rw [hchar] }
    have hp'vec : p'.vector = localAd nL p.vector := by
      apply Subtype.ext
      apply Dual.ext
      intro f
      rw [Flag.Parameter.vector_apply, localAd, Hom.tangent_apply, Flag.Parameter.vector_apply]
      have hpoly : p'.path.eval f = p.path.eval ((conjugate nL⁻¹).pull f) := by
        apply Polynomial.funext
        intro y
        change (Point.specializeAt y p'.path).eval f =
          (Point.specializeAt y p.path).eval ((conjugate nL⁻¹).pull f)
        rw [p'.path_at, p.path_at, ← Hom.point_eval, conjugate_at, inv_inv]
      rw [hpoly]
    have ha'0 : a' ≠ 0 := by
      intro h0
      have hb'0 : dG.rootReflection c b = 0 :=
        hπ.characterPull_injective redL redG F (h0.trans (map_zero w).symm)
      exact ((dG.positive _).mp hb'G).1 hb'0
    have hv'0 : p'.vector ≠ 0 := by
      rw [hp'vec]
      exact (localAdEquiv nL).map_ne_zero_iff.mpr (spacesL.plus_nonzero ha)
    have ha'L : a' ∈ dL.roots := by
      rcases spacesL.support a' ha'0 p'.vector hv'0 p'.vector_weight with hpos | hneg
      · exact hpos
      · exfalso
        obtain ⟨d, hdG, hwd⟩ := hπ.root_image_forward redL redG dL dG hneg
        have hd_eq : d = -(dG.rootReflection c b) :=
          hπ.characterPull_injective redL redG F (hwd.trans (map_neg w _).symm)
        have hpos1 := spacesG.support.positive _ hb'G
        have hpos2 := spacesG.support.positive _ (hd_eq ▸ hdG)
        have hneg_ht : dG.height (-(dG.rootReflection c b)) = -dG.height (dG.rootReflection c b) := by
          simp [Flag.Data.height, neg_pair]
        omega
    exact (p'.contracted dL.twiceRho (spacesL.support.positive a' ha'L) x).rising
  -- Hence conjugation by `nL` preserves `F.U`, and pushing forward shows `q.n` preserves `FG.U`.
  have hconj_UL : ∀ u ∈ F.U, nL * u * nL⁻¹ ∈ F.U := by
    intro u hu
    have hrad : ∀ y, y ∈ F.U ↔ y ∈ F.T.rising dL.twiceRho := fun y =>
      Set.ext_iff.mp (dL.radicals redL).1 y
    rw [hrad]
    let M : Submonoid (L.Point K) :=
      { carrier := {y | nL * y * nL⁻¹ ∈ F.T.rising dL.twiceRho}
        one_mem' := by simp [(F.T.rising dL.twiceRho).one_mem]
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ => by
          change nL * (y₁ * y₂) * nL⁻¹ ∈ F.T.rising dL.twiceRho
          have heq : nL * (y₁ * y₂) * nL⁻¹ = (nL * y₁ * nL⁻¹) * (nL * y₂ * nL⁻¹) := by
            simp only [mul_assoc, inv_mul_cancel_left]
          rw [heq]
          exact (F.T.rising dL.twiceRho).mul_mem hy₁ hy₂ }
    have hsub : Submonoid.closure {y | ∃ a, ∃ h : a ∈ dL.roots, ∃ x, (rL.root a h).plus.u x = y} ≤ M := by
      apply Submonoid.closure_le.mpr
      rintro _ ⟨a, ha, x, rfl⟩
      exact hconj_gen a ha x
    exact hsub (rL.upper hu)
  have hconj_UG : ∀ u ∈ FG.U, q.n * u * q.n⁻¹ ∈ FG.U := by
    intro u hu
    obtain ⟨uL, huL, rfl⟩ := (hπ.pushFlag_U_bij redL redG F).surjOn hu
    rw [← hnL, ← map_inv, ← map_mul, ← map_mul]
    exact (hπ.pushFlag_U_bij redL redG F).mapsTo (hconj_UL uL huL)
  -- Conjugating `q.plus.vector` by `q.n` produces a nonzero weight `(-c)` vector in `Lie(FG.plus)`.
  let v := localAd q.n q.plus.vector
  have hv0 : v ≠ 0 := (localAdEquiv q.n).map_ne_zero_iff.mpr (spacesG.plus_nonzero hcG)
  have hvw : FG.T.Weight (-c) v := by
    have h := Flag.Implements.adjoint q.implements q.plus.vector_weight
    rwa [dG.reflection_neg c hcG] at h
  have hvB : v ∈ subgroupLie FG.plus := by
    have hradG : ∀ y, y ∈ FG.U ↔ y ∈ FG.T.rising dG.twiceRho := fun y =>
      Set.ext_iff.mp (dG.radicals redG).1 y
    have hq_in : q.plus.vector ∈ subgroupLie (FG.T.rising dG.twiceRho) :=
      q.plus.vector_in (fun x => (hradG _).mp (q.positive x))
    intro f hf
    apply hq_in
    intro u hu
    change u.eval ((conjugate q.n⁻¹).pull f) = 0
    rw [← Hom.point_eval, conjugate_at, inv_inv]
    exact hf _ (hconj_UG u ((hradG u).mpr hu)).1
  have hncG : -c ∈ dG.roots :=
    (dG.positive (-c)).mpr ⟨neg_ne_zero.mpr ((dG.positive c).mp hcG).1, v, hvB, hv0, hvw⟩
  have hpos1 := spacesG.support.positive c hcG
  have hpos2 := spacesG.support.positive (-c) hncG
  have hneg_ht : dG.height (-c) = -dG.height c := by simp [Flag.Data.height, neg_pair]
  omega

/-- Every positive root of `pushFlag F` pulls back to a positive root of `F`. -/
theorem root_pull (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    {b : (hπ.pushFlag redL redG F).P} (hb : b ∈ dG.roots) :
    hπ.characterPull redL redG F b ∈ dL.roots := by
  let FG := hπ.pushFlag redL redG F
  let w := hπ.characterPull redL redG F
  have : IsDomain A := redL.domain
  have : IsDomain B := redG.domain
  obtain ⟨rankL, hrL⟩ := root_structure K L redL F dL
  obtain ⟨rankG, hrG⟩ := root_structure K G redG FG dG
  have hsL : dL.RootSupport := (rankL.spaces hrL).support
  have hsG : dG.RootSupport := (rankG.spaces hrG).support
  have hpG : dG.PositiveHeights := hsG.positive
  have aux (n : ℕ) (b : FG.P) (hb : b ∈ dG.roots) (hn : dG.height b ≤ n) : w b ∈ dL.roots := by
    induction n generalizing b with
    | zero =>
      have := hpG b hb
      omega
    | succ n ih =>
      by_cases hsimp : b ∈ Flag.Data.simpleRoots dG.roots
      · exact hπ.simple_root_pull redL redG dL dG hsimp
      · -- Pick a simple root `c` with `pair b (coroot c) > 0`.
        have hpos_m : 0 < dG.metric b b := dG.metric_pos ((dG.positive b).mp hb).1
        have hex : ∃ c ∈ Flag.Data.simpleRoots dG.roots, 0 < dG.metric c b := by
          by_contra! hle
          have hmem : b ∈ AddSubmonoid.closure (Flag.Data.simpleRoots dG.roots : Set FG.P) := by
            rw [← hpG.simple_closure (Finset.Subset.refl _)]
            exact AddSubmonoid.subset_closure hb
          have hmb : ∀ z ∈ AddSubmonoid.closure (Flag.Data.simpleRoots dG.roots : Set FG.P),
              dG.metric z b ≤ 0 := by
            intro z hz
            induction hz using AddSubmonoid.closure_induction with
            | mem c hc => exact hle c hc
            | zero => simp [Flag.Data.metric]
            | add x y _ _ hx hy => rw [dG.index_metric_add]; linarith
          exact not_le_of_gt hpos_m (hmb b hmem)
        obtain ⟨c, hc_simp, hmc⟩ := hex
        have hcG : c ∈ dG.roots := (Flag.Data.mem_simpleRoots.mp hc_simp).1
        have hne : c ≠ b := fun e => hsimp (e ▸ hc_simp)
        have hpair : 0 < Lattice.pair b (dG.coroot c) := by
          have hm := dG.metric_pair hcG b
          have hsym := dG.metric_symm c b
          have hcc : 0 < dG.metric c c := dG.metric_pos ((dG.positive c).mp hcG).1
          by_contra! hle
          have hprod : Lattice.pair b (dG.coroot c) * dG.metric c c ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle hcc.le
          omega
        let b' := dG.rootReflection c b
        have hb'G : b' ∈ dG.roots := hsG.simple_reflects hrG hc_simp hb hne
        have hht : dG.height b' ≤ n := by
          have hhc : 0 < dG.height c := hpG c hcG
          have heq : dG.height b' = dG.height b - Lattice.pair b (dG.coroot c) * dG.height c := by
            simp only [b', Flag.Data.reflection_apply, Flag.Data.height, sub_pair, smul_pair]
          have hprod : 0 < Lattice.pair b (dG.coroot c) * dG.height c := mul_pos hpair hhc
          push_cast at hn
          omega
        have hwb' : w b' ∈ dL.roots := ih b' hb'G hht
        have hwc : w c ∈ dL.roots := hπ.simple_root_pull redL redG dL dG hc_simp
        have hrefl : dL.rootReflection (w c) (w b') = w b := by
          rw [← hπ.reflection_push redL redG dL dG hcG hwc b']
          change w (dG.rootReflection c (dG.rootReflection c b)) = w b
          have hinv := dG.reflection_involution c hcG
          have hbb : dG.rootReflection c (dG.rootReflection c b) = b := by
            change (dG.rootReflection c * dG.rootReflection c) b = b
            rw [hinv]
            rfl
          rw [hbb]
        rcases hsL.signed (w c) hwc (w b') hwb' with hpos | hneg
        · rwa [hrefl] at hpos
        · exfalso
          rw [hrefl] at hneg
          obtain ⟨d, hdG, hwd⟩ := hπ.root_image_forward redL redG dL dG hneg
          have hd_eq : d = -b :=
            hπ.characterPull_injective redL redG F (hwd.trans (map_neg w b).symm)
          have hpos1 := hpG b hb
          have hpos2 := hpG (-b) (hd_eq ▸ hdG)
          have hneg_ht : dG.height (-b) = -dG.height b := by simp [Flag.Data.height, neg_pair]
          omega
  exact aux (dG.height b).toNat b hb (by omega)

/-- The character pullback map induces a bijection `dG.roots ≃ dL.roots`. -/
theorem roots_image_eq (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data) :
    dG.roots.image (hπ.characterPull redL redG F) = dL.roots := by
  classical
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hπ.root_pull redL redG dL dG hb
  · intro ha
    exact hπ.root_image_forward redL redG dL dG ha

/-- The character pullback map preserves the Kostant cascade. -/
theorem cascade_image_eq (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data) :
    dG.cascade.image (hπ.characterPull redL redG F) = dL.cascade := by
  classical
  let FG := hπ.pushFlag redL redG F
  let w := hπ.characterPull redL redG F
  have hw_inj : Function.Injective w := hπ.characterPull_injective redL redG F
  have hhighest : ∀ {S : Finset FG.P} {a : FG.P}, Highest S a → Highest (S.image w) (w a) := by
    intro S a ⟨ha, hmax⟩
    refine ⟨Finset.mem_image_of_mem w ha, ?_⟩
    intro x hx hsub
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    have hclos : ((S.image w : Finset F.P) : Set F.P) = w.toAddMonoidHom '' (S : Set FG.P) := by
      ext y; simp
    rw [hclos, ← AddMonoidHom.map_mclosure (f := w.toAddMonoidHom)] at hsub
    obtain ⟨y, hy, hyw⟩ := hsub
    have heq : b - a = y := hw_inj ((map_sub w b a).trans hyw.symm)
    rw [hmax b hb (heq ▸ hy)]
  have htransport : ∀ {S C : Finset FG.P}, S ⊆ dG.roots →
      Cascade dG.coroot S C → Cascade dL.coroot (S.image w) (C.image w) := by
    intro S C hS hc
    induction hc with
    | empty =>
      simp only [Finset.image_empty]
      exact .empty
    | @step S C a hi rest ih =>
      rw [Finset.image_insert]
      refine Cascade.step (hhighest hi) ?_
      have hfilt : (S.image w).filter (fun x => Lattice.pair x (dL.coroot (w a)) = 0) =
          (S.filter (fun b => Lattice.pair b (dG.coroot a) = 0)).image w := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨b, hb, rfl⟩, hpair⟩
          refine ⟨b, ⟨hb, ?_⟩, rfl⟩
          rw [hπ.pair_push redL redG dL dG (hS hi.1) (hπ.root_pull redL redG dL dG (hS hi.1)) b]
          exact hpair
        · rintro ⟨b, ⟨hb, hpair⟩, rfl⟩
          refine ⟨⟨b, hb, rfl⟩, ?_⟩
          rw [← hπ.pair_push redL redG dL dG (hS hi.1) (hπ.root_pull redL redG dL dG (hS hi.1)) b]
          exact hpair
      rw [hfilt]
      exact ih ((Finset.filter_subset _ _).trans hS)
  have hcas : Cascade dL.coroot dL.roots (dG.cascade.image w) := by
    rw [← hπ.roots_image_eq redL redG dL dG]
    exact htransport (Finset.Subset.refl _) dG.recursion
  have : IsDomain A := redL.domain
  obtain ⟨rankL, hrL⟩ := root_structure K L redL F dL
  have hsL : dL.RootSupport := (rankL.spaces hrL).support
  exact ((hsL.subsystem.cascade_iff hsL.positive).mp hcas).unique hsL.component_cascade

/-- Pushing a choice of cascade rank-one parameters from `L` to `G` along `π`. -/
def pushCascade (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    (rL : dL.CascadeParameters) : dG.CascadeParameters where
  root i :=
    let FG := hπ.pushFlag redL redG F
    let w := hπ.characterPull redL redG F
    have hiL : w i.val ∈ dL.cascade := by
      rw [← hπ.cascade_image_eq redL redG dL dG]
      exact Finset.mem_image_of_mem w i.property
    let p : dL.Root (w i.val) := rL.root ⟨w i.val, hiL⟩
    have hiG : i.val ∈ dG.roots := dG.recursion.subset i.property
    have hiwL : w i.val ∈ dL.roots := dL.recursion.subset hiL
    { plus := hπ.pushParameter redL redG F p.plus
      minus := hπ.pushParameterNeg redL redG F p.minus
      positive := fun x => (hπ.pushFlag_U_bij redL redG F).mapsTo (p.positive x)
      negative := fun x => (hπ.pushFlag_Uminus_bij redL redG F).mapsTo (p.negative x)
      n := π.point p.n
      gauss := fun z => by
        have hg := congrArg π.point (p.gauss z)
        simp only [map_mul] at hg
        have htor : π.point (F.T.τ (cocharacter (dL.coroot (w i.val)) z)) =
            FG.T.τ (cocharacter (dG.coroot i.val) z) := by
          rw [hπ.characterPull_spec redL redG F, pull_cochar,
            hπ.coroot_push redL redG dL dG hiG hiwL]
        rw [htor] at hg
        exact hg }

/-- The pushed cascade involution is the image of `rL.n` under `π`. -/
theorem pushCascade_n (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    (rL : dL.CascadeParameters) :
    (hπ.pushCascade redL redG dL dG rL).n = π.point rL.n := by
  let w := hπ.characterPull redL redG F
  have hw_mem (i : dG.cascade) : w i.val ∈ dL.cascade := by
    rw [← hπ.cascade_image_eq redL redG dL dG]
    exact Finset.mem_image_of_mem w i.property
  let e : dG.cascade → dL.cascade := fun i => ⟨w i.val, hw_mem i⟩
  have he_inj : Function.Injective e := fun i j hij =>
    Subtype.ext (hπ.characterPull_injective redL redG F (congrArg Subtype.val hij))
  have he_surj : Function.Surjective e := by
    intro j
    have hj : j.val ∈ dG.cascade.image w := by
      rw [hπ.cascade_image_eq redL redG dL dG]
      exact j.property
    obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hj
    exact ⟨⟨b, hb⟩, Subtype.ext hwb⟩
  let l : List dL.cascade := dG.order.map e
  have hl_nodup : l.Nodup := (dG.ordered_nodup dG.ordered).map he_inj
  have hl_all : ∀ j : dL.cascade, j ∈ l := fun j => by
    obtain ⟨i, rfl⟩ := he_surj j
    exact List.mem_map_of_mem (dG.order_mem i)
  have hprodL := rL.product redL l hl_nodup hl_all
  rw [← hprodL, map_list_prod]
  simp only [l, List.map_map, Flag.Data.CascadeParameters.n]
  congr 1

/-- The pushed cascade nilpotent element is the image of `rL.X` under `dπ`. -/
theorem pushCascade_X (redL : L.Reductive) (redG : G.Reductive) {F : L.Flag}
    (dL : F.Data) (dG : (hπ.pushFlag redL redG F).Data)
    (rL : dL.CascadeParameters) :
    (hπ.pushCascade redL redG dL dG rL).X = π.tangent rL.X := by
  let w := hπ.characterPull redL redG F
  have hw_mem (i : dG.cascade) : w i.val ∈ dL.cascade := by
    rw [← hπ.cascade_image_eq redL redG dL dG]
    exact Finset.mem_image_of_mem w i.property
  let eFun : dG.cascade → dL.cascade := fun i => ⟨w i.val, hw_mem i⟩
  have he_bij : Function.Bijective eFun :=
    ⟨fun i j hij => Subtype.ext (hπ.characterPull_injective redL redG F (congrArg Subtype.val hij)),
     fun j => by
       have hj : j.val ∈ dG.cascade.image w := by
         rw [hπ.cascade_image_eq redL redG dL dG]
         exact j.property
       obtain ⟨b, hb, hwb⟩ := Finset.mem_image.mp hj
       exact ⟨⟨b, hb⟩, Subtype.ext hwb⟩⟩
  let e : dG.cascade ≃ dL.cascade := Equiv.ofBijective eFun he_bij
  simp only [Flag.Data.CascadeParameters.X, map_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change (hπ.pushParameterNeg redL redG F (rL.root (e i)).minus).vector =
    π.tangent (rL.root (e i)).minus.vector
  exact hπ.pushParameterNeg_vector redL redG F (rL.root (e i)).minus

end CentralIsogeny
end RootTransport
end
end CharTwo.AffineGroup
