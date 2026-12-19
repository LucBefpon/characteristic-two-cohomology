import CharTwo.CentralIsogeny
import CharTwo.Main
import CharTwo.SymbolIndexFlags
import CharTwo.SymbolIndexCharts
import CharTwo.SymbolPGLTransport
import CharTwo.VertexCentralCharacter
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Center containment and flag transport along a central isogeny

In any connected reductive group over an algebraically closed field of
characteristic two, every central ground-field point lies in every maximal
torus, and hence no nontrivial central involution exists on ground-field points.

For a central isogeny `π : L.Hom G` between connected reductive groups, every
flag `F_L` of `L` pushes forward to a flag `F_G` of `G` of the same rank,
inducing an injective character pullback `w : F_G.P →ₗ[ℤ] F_L.P` and group
isomorphisms on the positive and negative unipotent radicals.
-/

namespace CharTwo.AffineGroup
open CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

section CenterInTorus
variable {G : AffineGroup K A}

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Any element of `T.rising η` fixed by the cocharacter flow is trivial. -/
theorem Torus.rising_eq_one_of_flow {r : ℕ} (T : G.Torus r) {η : Lattice r} {u : G.Point K}
    (hu : u ∈ T.rising η) (hfix : ∀ z : Kˣ, T.flow η z u = u) : u = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨p, hp0, hpe⟩ := (show T.Collapses η u from hu) a
  have hpC : p = C (u.eval a) := by
    apply poly_units_ext
    intro z
    rw [hpe z, hfix z, eval_C]
  rw [hpC, eval_C] at hp0
  exact hp0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Torus.rising_inf_torus {r : ℕ} (T : G.Torus r) (η : Lattice r) :
    T.rising η ⊓ T.τ.range = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxr, hxt⟩
  exact T.rising_eq_one_of_flow hxr fun z => T.flow_fixed η z hxt

/-- Every central `K`-point of a connected reductive group lies in every maximal torus. -/
theorem center_le_torus (red : G.Reductive) {r : ℕ} (T : G.Torus r) (ht : T.Maximal) :
    Subgroup.center (G.Point K) ≤ T.τ.range := by
  let := red.domain
  obtain ⟨W, _, _, ρ, D, hD⟩ := G.lineOrbit_exists
  let := hD.finite
  let s := T.split_regular hD.regular
  obtain ⟨η, hr, _⟩ := T.regular_line_exists s
  have hself := T.self_of_maximal red ht
  have hv : SubgroupDirections (⊤ : Subgroup (G.Point K)) (T.cell η) :=
    ⟨fun _ _ => Subgroup.mem_top _, fun x _ => T.cell_directions hself hr red x⟩
  intro c hc
  obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, _, ⟨x, hx, y, hy, rfl⟩, he⟩ := hv.translate
    (red.connected K) (T.cell_parametrized η) (Subgroup.mem_top c)
  dsimp only at he
  have hrel : p⁻¹ * c * x = q * y⁻¹ := by
    rw [mul_assoc, ← mul_left_inj y, inv_mul_cancel_right, mul_assoc, mul_assoc, ← he,
      inv_mul_cancel_left]
  have hpc : p⁻¹ * c = c * p⁻¹ := Subgroup.mem_center_iff.mp hc p⁻¹
  rw [hpc, mul_assoc] at hrel
  have hc_eq : c = (q * y⁻¹) * (p⁻¹ * x)⁻¹ := by
    rw [← hrel, mul_inv_cancel_right]
  have hqy : q * y⁻¹ ∈ T.half (-η) := (T.half (-η)).mul_mem hq ((T.half (-η)).inv_mem hy)
  have hpx : (p⁻¹ * x)⁻¹ ∈ T.half η := (T.half η).inv_mem ((T.half η).mul_mem ((T.half η).inv_mem hp) hx)
  obtain ⟨t₂, ht₂, u₂, hu₂, h2⟩ := T.half_mem.mp hqy
  obtain ⟨t₁, ht₁, u₁, hu₁, h1⟩ := T.half_mem.mp hpx
  let u₂' : G.Point K := t₁⁻¹ * u₂ * t₁
  have hu₂' : u₂' ∈ T.rising (-η) := by
    have := T.rising_normal (-η) t₁⁻¹ (T.τ.range.inv_mem ht₁) u₂ hu₂
    simpa only [u₂', inv_inv] using this
  have hdecomp : c = (t₂ * t₁) * (u₂' * u₁) := by
    rw [hc_eq, ← h2, ← h1]
    simp only [u₂', mul_assoc, mul_inv_cancel_left]
  let d' : G.Point K := (t₂ * t₁)⁻¹ * c
  have hd'_eq : d' = u₂' * u₁ := by rw [show d' = (t₂ * t₁)⁻¹ * c from rfl, hdecomp, inv_mul_cancel_left]
  have hd'_comm : ∀ g ∈ T.τ.range, g * d' * g⁻¹ = d' := by
    intro g hg
    have ht12 : t₂ * t₁ ∈ T.τ.range := T.τ.range.mul_mem ht₂ ht₁
    obtain ⟨s₁, hs₁⟩ := ht12
    obtain ⟨s₂, hs₂⟩ := hg
    have hgt : g * (t₂ * t₁)⁻¹ = (t₂ * t₁)⁻¹ * g := by
      rw [← hs₁, ← hs₂, ← map_inv, ← map_mul, ← map_mul, mul_comm]
    have hgc : g * c = c * g := Subgroup.mem_center_iff.mp hc g
    change g * ((t₂ * t₁)⁻¹ * c) * g⁻¹ = (t₂ * t₁)⁻¹ * c
    calc g * ((t₂ * t₁)⁻¹ * c) * g⁻¹
        = (t₂ * t₁)⁻¹ * (g * c * g⁻¹) := by rw [← mul_assoc, hgt]; simp only [mul_assoc]
      _ = (t₂ * t₁)⁻¹ * c := by rw [hgc, mul_assoc, mul_inv_cancel, mul_one]
  have hfix (g : G.Point K) (hg : g ∈ T.τ.range) :
      g * u₁ * g⁻¹ = u₁ ∧ g * u₂' * g⁻¹ = u₂' := by
    have heq : (g * u₂' * g⁻¹) * (g * u₁ * g⁻¹) = u₂' * u₁ := by
      rw [← hd'_eq, ← hd'_comm g hg, hd'_eq]
      simp only [mul_assoc, inv_mul_cancel_left]
    have hside : u₂'⁻¹ * (g * u₂' * g⁻¹) = u₁ * (g * u₁ * g⁻¹)⁻¹ := by
      rw [← mul_left_inj (g * u₁ * g⁻¹), mul_assoc, heq, inv_mul_cancel_left, inv_mul_cancel_right]
    have hmemL : u₂'⁻¹ * (g * u₂' * g⁻¹) ∈ T.rising (-η) :=
      (T.rising (-η)).mul_mem ((T.rising (-η)).inv_mem hu₂') (T.rising_normal (-η) g hg u₂' hu₂')
    have hmemR : u₁ * (g * u₁ * g⁻¹)⁻¹ ∈ T.rising η :=
      (T.rising η).mul_mem hu₁ ((T.rising η).inv_mem (T.rising_normal η g hg u₁ hu₁))
    have hmemT : u₁ * (g * u₁ * g⁻¹)⁻¹ ∈ T.τ.range := by
      rw [← T.half_intersection η]
      exact ⟨T.rising_half η hmemR, by rw [← hside]; exact T.rising_half (-η) hmemL⟩
    have h1eq : u₁ * (g * u₁ * g⁻¹)⁻¹ = 1 :=
      (Subgroup.mem_bot.mp (by rw [← T.rising_inf_torus η]; exact ⟨hmemR, hmemT⟩))
    have h2eq : u₂'⁻¹ * (g * u₂' * g⁻¹) = 1 := hside.trans h1eq
    exact ⟨(mul_inv_eq_one.mp h1eq).symm, (inv_mul_eq_one.mp h2eq).symm⟩
  have hu₁_one : u₁ = 1 :=
    T.rising_eq_one_of_flow hu₁ fun z => by
      rw [T.flow_eq]; exact (hfix _ ⟨_, rfl⟩).1
  have hu₂'_one : u₂' = 1 :=
    T.rising_eq_one_of_flow hu₂' fun z => by
      rw [T.flow_eq]; exact (hfix _ ⟨_, rfl⟩).2
  rw [hdecomp, hu₁_one, hu₂'_one, mul_one, mul_one]
  exact T.τ.range.mul_mem ht₂ ht₁

/-- A connected reductive group in characteristic two has no nontrivial
central involution on ground-field points. -/
theorem center_involution_eq_one (red : G.Reductive) {c : G.Point K}
    (hc : c ∈ Subgroup.center (G.Point K)) (hsq : c ^ 2 = 1) : c = 1 := by
  obtain ⟨F⟩ := (root_data_existence K G red).1
  obtain ⟨t, ht⟩ := center_le_torus red F.T F.maximal hc
  rw [← ht] at hsq ⊢
  rw [← map_pow, ← map_one F.T.τ] at hsq
  have ht1 : t ^ 2 = 1 := F.T.injective hsq
  have ht0 : t = 1 := by
    funext i
    apply Units.ext
    have hi : ((t i : Kˣ) : K) ^ 2 = 1 ^ 2 := by
      have := congrArg (fun u : TorusPoints K F.rank => (u i : K)) ht1
      simpa [Units.val_pow_eq_pow_val] using this
    exact frobenius_inj K 2 hi
  rw [ht0, map_one]

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
/-- A torus has no nontrivial unipotent `K`-points in characteristic two. -/
theorem Torus.unipotent_eq_one {r : ℕ} (T : G.Torus r) {x : G.Point K}
    (hx : x ∈ T.τ.range) {n : ℕ} (hn : x ^ (2 ^ n : ℕ) = 1) : x = 1 := by
  obtain ⟨t, rfl⟩ := hx
  rw [← map_pow, ← map_one T.τ] at hn
  have ht1 : t ^ (2 ^ n : ℕ) = 1 := T.injective hn
  have ht0 : t = 1 := by
    funext i
    apply Units.ext
    have hi : ((t i : Kˣ) : K) ^ (2 ^ n : ℕ) = (1 : K) ^ (2 ^ n : ℕ) := by
      have := congrArg (fun u : TorusPoints K r => (u i : K)) ht1
      simpa [Units.val_pow_eq_pow_val] using this
    exact iterateFrobenius_inj K 2 n hi
  rw [ht0, map_one]

end CenterInTorus

section TopologyHelpers
variable {G : AffineGroup K A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem closed_empty (G : AffineGroup K A) : G.Closed (∅ : Set (G.Point K)) := by
  intro x _
  refine ⟨fun _ => (1 : K), ⟨1, fun _ => (1 : A), fun _ => 1, fun _ => by simp⟩,
    one_ne_zero, fun _ h => (Set.notMem_empty _ h).elim⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem closed_inter {U V : Set (G.Point K)} (hU : G.Closed U) (hV : G.Closed V) :
    G.Closed (U ∩ V) := by
  intro x hx
  by_cases hxU : x ∈ U
  · obtain ⟨f, hf, hfx, hfV⟩ := hV x fun hxV => hx ⟨hxU, hxV⟩
    exact ⟨f, hf, hfx, fun y hy => hfV y hy.2⟩
  · obtain ⟨f, hf, hfx, hfU⟩ := hU x hxU
    exact ⟨f, hf, hfx, fun y hy => hfU y hy.1⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem closed_union {U V : Set (G.Point K)} (hU : G.Closed U) (hV : G.Closed V) :
    G.Closed (U ∪ V) := by
  intro x hx
  obtain ⟨f, hf, hfx, hfU⟩ := hU x fun h => hx (Or.inl h)
  obtain ⟨g, hg, hgx, hgV⟩ := hV x fun h => hx (Or.inr h)
  obtain ⟨a, ha⟩ := hf.represent
  obtain ⟨b, hb⟩ := hg.represent
  refine ⟨fun y => y.eval (a * b), ⟨1, fun _ => a * b, fun _ => 1, fun _ => by simp⟩, ?_, ?_⟩
  · dsimp only
    rw [map_mul, ← ha, ← hb]
    exact mul_ne_zero hfx hgx
  · rintro y (hy | hy)
    · dsimp only
      rw [map_mul, ← ha, hfU y hy, zero_mul]
    · dsimp only
      rw [map_mul, ← hb, hgV y hy, mul_zero]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
private theorem connected_image_hom {L : AffineGroup K A} {G : AffineGroup K B}
    (π : L.Hom G) {S : Set (L.Point K)} (hS : L.Connected S) :
    G.Connected (π.point '' S) := by
  refine ⟨hS.1.image _, fun U V hU hV hcov hdisj => ?_⟩
  have he : S ⊆ π.point ⁻¹' U ∪ π.point ⁻¹' V := fun x hx => hcov ⟨x, hx, rfl⟩
  have hd : S ∩ π.point ⁻¹' U ∩ π.point ⁻¹' V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨hx, hxU⟩, hxV⟩
    exact Set.notMem_empty _ (hdisj ▸ (show π.point x ∈ π.point '' S ∩ U ∩ V from
      ⟨⟨⟨x, hx, rfl⟩, hxU⟩, hxV⟩))
  exact (hS.2 _ _ (π.preimage_closed hU) (π.preimage_closed hV) he hd).imp
    Set.image_subset_iff.mpr Set.image_subset_iff.mpr

omit [CharP K 2] [IsAlgClosed K] in
/-- Every closed subset of a finite-type affine group is a finite union of
closed connected subsets. -/
private theorem closed_finite_connected_cover {Z : Set (G.Point K)} (hZ : G.Closed Z) :
    ∃ (n : ℕ) (S : Fin n → Set (G.Point K)),
      (∀ i, S i ⊆ Z ∧ G.Closed (S i) ∧ G.Connected (S i)) ∧
      Z ⊆ ⋃ i, S i := by
  let := Algebra.FiniteType.isNoetherianRing K A
  have hwf : WellFounded (fun I J : Ideal A => J < I) := IsNoetherian.wf inferInstance
  suffices ∀ I : Ideal A, ∀ Z : Set (G.Point K), G.Closed Z → vanishIdeal Z = I →
      ∃ (n : ℕ) (S : Fin n → Set (G.Point K)),
        (∀ i, S i ⊆ Z ∧ G.Closed (S i) ∧ G.Connected (S i)) ∧ Z ⊆ ⋃ i, S i from
    this (vanishIdeal Z) Z hZ rfl
  intro I
  refine hwf.induction (C := fun I => ∀ Z : Set (G.Point K), G.Closed Z → vanishIdeal Z = I →
      ∃ (n : ℕ) (S : Fin n → Set (G.Point K)),
        (∀ i, S i ⊆ Z ∧ G.Closed (S i) ∧ G.Connected (S i)) ∧ Z ⊆ ⋃ i, S i) I ?_
  intro I ih Z hZ hIZ
  rcases Set.eq_empty_or_nonempty Z with rfl | hne
  · exact ⟨0, Fin.elim0, fun i => i.elim0, Set.empty_subset _⟩
  by_cases hconn : G.Connected Z
  · exact ⟨1, fun _ => Z, fun _ => ⟨Set.Subset.refl _, hZ, hconn⟩,
      fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩⟩
  have hsplit : ∃ U V : Set (G.Point K), G.Closed U ∧ G.Closed V ∧
      Z ⊆ U ∪ V ∧ Z ∩ U ∩ V = ∅ ∧ ¬ Z ⊆ U ∧ ¬ Z ⊆ V := by
    unfold Connected at hconn
    push Not at hconn
    obtain ⟨U, V, hU, hV, hcov, hdisj, hnU, hnV⟩ := hconn hne
    exact ⟨U, V, hU, hV, hcov, hdisj, hnU, hnV⟩
  obtain ⟨U, V, hU, hV, hcov, hdisj, hnU, hnV⟩ := hsplit
  have hZU : G.Closed (Z ∩ U) := closed_inter hZ hU
  have hZV : G.Closed (Z ∩ V) := closed_inter hZ hV
  have hltU : I < vanishIdeal (Z ∩ U) := by
    rw [← hIZ]
    refine lt_of_le_of_ne (fun a ha x hx => ha x hx.1) fun heq => hnU fun x hx => ?_
    have hmem : x ∈ Z ∩ U := hZU.test fun a ha => by
      have ha' : a ∈ vanishIdeal Z := heq ▸ ha
      exact ha' x hx
    exact hmem.2
  have hltV : I < vanishIdeal (Z ∩ V) := by
    rw [← hIZ]
    refine lt_of_le_of_ne (fun a ha x hx => ha x hx.1) fun heq => hnV fun x hx => ?_
    have hmem : x ∈ Z ∩ V := hZV.test fun a ha => by
      have ha' : a ∈ vanishIdeal Z := heq ▸ ha
      exact ha' x hx
    exact hmem.2
  obtain ⟨n₁, S₁, hS₁, hcov₁⟩ := ih (vanishIdeal (Z ∩ U)) hltU (Z ∩ U) hZU rfl
  obtain ⟨n₂, S₂, hS₂, hcov₂⟩ := ih (vanishIdeal (Z ∩ V)) hltV (Z ∩ V) hZV rfl
  refine ⟨n₁ + n₂, Fin.append S₁ S₂, fun i => ?_, fun x hx => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact ⟨(hS₁ i).1.trans Set.inter_subset_left, (hS₁ i).2.1, (hS₁ i).2.2⟩
    · rw [Fin.append_right]
      exact ⟨(hS₂ j).1.trans Set.inter_subset_left, (hS₂ j).2.1, (hS₂ j).2.2⟩
  · rcases hcov hx with hxU | hxV
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov₁ ⟨hx, hxU⟩)
      exact Set.mem_iUnion.mpr ⟨Fin.castAdd n₂ i, by rw [Fin.append_left]; exact hi⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov₂ ⟨hx, hxV⟩)
      exact Set.mem_iUnion.mpr ⟨Fin.natAdd n₁ j, by rw [Fin.append_right]; exact hj⟩

omit [CharP K 2] [IsAlgClosed K] in
/-- Every closed subgroup of a finite-type affine group is covered by finitely many
left cosets of its identity component `neutral H`. -/
theorem closed_finite_cosets {H : Subgroup (G.Point K)} (hH : G.Closed (H : Set (G.Point K))) :
    ∃ (n : ℕ) (g : Fin n → G.Point K),
      (∀ i, g i ∈ H) ∧
      ∀ x ∈ H, ∃ i, x ∈ (fun y => g i * y) '' (neutral H : Set (G.Point K)) := by
  obtain ⟨n, S, hS, hcov⟩ := closed_finite_connected_cover hH
  choose g hg using fun i => (hS i).2.2.1
  refine ⟨n, g, fun i => (hS i).1 (hg i), fun x hx => ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hx)
  refine ⟨i, (g i)⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
  have hT : (fun y => (g i)⁻¹ * y) '' S i ⊆ (H : Set (G.Point K)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact H.mul_mem (H.inv_mem ((hS i).1 (hg i))) ((hS i).1 hy)
  exact subset_neutral hT ((hS i).2.2.translate_image (g i))
    ⟨g i, hg i, inv_mul_cancel _⟩ ⟨x, hxi, rfl⟩

end TopologyHelpers

namespace CentralIsogeny
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G} (hπ : CentralIsogeny π)
include hπ

omit [CharP K 2] [Algebra.FiniteType K B] in
/-- If `J ≤ G(K)` is closed and connected, the identity component of its preimage
in `L(K)` maps onto `J`. -/
theorem neutral_comap_map {J : Subgroup (G.Point K)}
    (hJc : G.Closed (J : Set (G.Point K))) (hJconn : G.Connected (J : Set (G.Point K))) :
    (neutral (J.comap π.point)).map π.point = J := by
  let H := neutral (J.comap π.point)
  have hle : H.map π.point ≤ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact neutral_le (J.comap π.point) hx
  refine le_antisymm hle ?_
  have hpre : L.Closed ((J.comap π.point : Subgroup (L.Point K)) : Set (L.Point K)) :=
    π.preimage_closed hJc
  have hHclosed : L.Closed (H : Set (L.Point K)) := neutral_closed hpre
  obtain ⟨n, g, hg, hcov⟩ := closed_finite_cosets hpre
  let C : Subgroup (G.Point K) := H.map π.point
  have hCclosed : G.Closed (C : Set (G.Point K)) := hπ.image_closed hHclosed
  have hcoset_closed (y : G.Point K) : G.Closed ((fun z => y * z) '' (C : Set (G.Point K))) := by
    have heq : (fun z => y * z) '' (C : Set (G.Point K)) =
        (fun z => y⁻¹ * z) ⁻¹' (C : Set (G.Point K)) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [mul_assoc] using hw
      · intro hz; exact ⟨y⁻¹ * z, hz, mul_inv_cancel_left y z⟩
    rw [heq]
    exact hCclosed.translate_pull y
  let U : Set (G.Point K) := (C : Set (G.Point K))
  let V : Set (G.Point K) := ⋃ i : {i : Fin n // π.point (g i) ∉ C},
    (fun z => π.point (g i.val) * z) '' (C : Set (G.Point K))
  have hVclosed : G.Closed V := by
    classical
    have hfin : ∀ (s : Finset {i : Fin n // π.point (g i) ∉ C}),
        G.Closed (⋃ i ∈ s, (fun z => π.point (g i.val) * z) '' (C : Set (G.Point K))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using closed_empty G
      | @insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact closed_union (hcoset_closed _) ih
    have heqV : V = ⋃ i ∈ (Finset.univ : Finset {i : Fin n // π.point (g i) ∉ C}),
        (fun z => π.point (g i.val) * z) '' (C : Set (G.Point K)) := by
      ext z; simp [V]
    rw [heqV]
    exact hfin Finset.univ
  have hUVcov : (J : Set (G.Point K)) ⊆ U ∪ V := by
    intro y hy
    obtain ⟨x, rfl⟩ := hπ.point_surjective y
    obtain ⟨i, u, hu, hxu⟩ := hcov x hy
    by_cases hgi : π.point (g i) ∈ C
    · left
      rw [← hxu, map_mul]
      exact C.mul_mem hgi ⟨u, hu, rfl⟩
    · right
      refine Set.mem_iUnion.mpr ⟨⟨i, hgi⟩, π.point u, ⟨u, hu, rfl⟩, ?_⟩
      change π.point (g i) * π.point u = π.point x
      dsimp only at hxu
      rw [← map_mul, hxu]
  have hUVdisj : (J : Set (G.Point K)) ∩ U ∩ V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨⟨_, hzU⟩, hzV⟩
    obtain ⟨⟨i, hgi⟩, w, hw, rfl⟩ := Set.mem_iUnion.mp hzV
    exact hgi ((C.mul_mem_cancel_right hw).mp hzU)
  rcases hJconn.2 U V hCclosed hVclosed hUVcov hUVdisj with hJU | hJV
  · exact hJU
  · exfalso
    have h1 : (1 : G.Point K) ∈ (J : Set (G.Point K)) ∩ U ∩ V :=
      ⟨⟨J.one_mem, C.one_mem⟩, hJV J.one_mem⟩
    exact Set.notMem_empty _ (hUVdisj ▸ h1)

omit [CharP K 2] [Algebra.FiniteType K B] in
/-- Pushing a Borel subgroup forward along a central isogeny yields a Borel subgroup. -/
theorem push_borel {B₀ : Subgroup (L.Point K)} (hB : L.Borel B₀) :
    G.Borel (B₀.map π.point) := by
  have hBclosed : G.Closed ((B₀.map π.point : Subgroup (G.Point K)) : Set (G.Point K)) :=
    hπ.image_closed hB.1.1
  have hBconn : G.Connected ((B₀.map π.point : Subgroup (G.Point K)) : Set (G.Point K)) :=
    connected_image_hom π hB.1.2.1
  have hBsolv : Group.IsSolvable (B₀.map π.point) := by
    let := hB.1.2.2
    let φ : B₀ →* B₀.map π.point :=
      { toFun := fun x => ⟨π.point x.val, x.val, x.property, rfl⟩
        map_one' := Subtype.ext (map_one π.point)
        map_mul' := fun x y => Subtype.ext (map_mul π.point x.val y.val) }
    exact Group.isSolvable_of_surjective (f := φ) fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
  refine ⟨⟨hBclosed, hBconn, hBsolv⟩, fun J hJ hle => ?_⟩
  let H := neutral (J.comap π.point)
  have hpre_closed : L.Closed ((J.comap π.point : Subgroup (L.Point K)) : Set (L.Point K)) :=
    π.preimage_closed hJ.1
  have hpre_solv : Group.IsSolvable (J.comap π.point) := by
    let := hJ.2.2
    let φ : J.comap π.point →* J :=
      { toFun := fun x => ⟨π.point x.val, x.property⟩
        map_one' := Subtype.ext (map_one π.point)
        map_mul' := fun x y => Subtype.ext (map_mul π.point x.val y.val) }
    have hker_ab : IsMulCommutative φ.ker := by
      constructor; constructor
      intro x y
      apply Subtype.ext; apply Subtype.ext
      have hx : π.point x.val.val = 1 := congrArg Subtype.val x.property
      exact (Subgroup.mem_center_iff.mp (hπ.central K x.val.val hx) y.val.val).symm
    let := Group.isSolvable_of_comm (G := φ.ker)
    exact Group.isSolvable_of_ker_le_range φ.ker.subtype φ (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  have hH_solv : L.SolvableConnected H := neutral_solvable hpre_closed hpre_solv
  have hB_le_H : B₀ ≤ H :=
    subset_neutral (fun x hx => hle ⟨x, hx, rfl⟩) hB.1.2.1 B₀.one_mem
  have hHB : H = B₀ := hB.2 H hH_solv hB_le_H
  have hmap := hπ.neutral_comap_map hJ.1 hJ.2.1
  rw [← hmap]
  exact congrArg (Subgroup.map π.point) hHB

/-- Pushing a maximal torus forward along a central isogeny yields a maximal torus. -/
theorem push_torus (redL : L.Reductive) (redG : G.Reductive) {r : ℕ}
    (T : L.Torus r) (ht : T.Maximal) :
    ∃ (l : ℕ) (S : G.Torus l), S.Maximal ∧ S.τ.range = T.τ.range.map π.point := by
  have hclosed : G.Closed ((T.τ.range.map π.point : Subgroup (G.Point K)) : Set (G.Point K)) :=
    hπ.image_closed T.closed
  obtain ⟨l, S, hm⟩ := Torus.exists_maximal_in (T.τ.range.map π.point)
  obtain ⟨m, hmpos, hpow⟩ := hm.power (G.separating_of_smooth redG.smooth) hclosed
  have hSeq : S.τ.range = T.τ.range.map π.point := by
    refine le_antisymm hm.le ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := T.pow_surjective hmpos hx
    rw [map_pow]
    apply hpow _ ⟨y, hy, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hm.le hz
    obtain ⟨t₁, rfl⟩ := hw
    obtain ⟨t₂, rfl⟩ := hy
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm t₁ t₂]
  refine ⟨l, S, ?_, hSeq⟩
  intro k W hSW
  let H := neutral (W.τ.range.comap π.point)
  have hWclosed : G.Closed (W.τ.range : Set (G.Point K)) := W.closed
  have hWconn : G.Connected (W.τ.range : Set (G.Point K)) := W.connected_points
  have hTleH : T.τ.range ≤ H :=
    subset_neutral (fun x hx => hSW (hSeq ▸ ⟨x, hx, rfl⟩)) T.connected_points T.τ.range.one_mem
  have hHcomm : H ≤ Subgroup.centralizer (T.τ.range : Set (L.Point K)) := by
    intro h hh
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht'
    let commMap : A →ₐ[K] A := (L.generic * base A t * L.generic⁻¹ * base A t⁻¹).eval
    have hcomm_eval (x : L.Point K) (a : A) :
        (x * t * x⁻¹ * t⁻¹).eval a = x.eval (commMap a) := by
      have hxt : Point.extend x.eval (L.generic * base A t * L.generic⁻¹ * base A t⁻¹) =
          x * t * x⁻¹ * t⁻¹ := by
        simp only [map_mul, map_inv, extend_generic, extend_base]
        rfl
      rw [← hxt, Point.extend_eval]
    have hfiber_closed (c : L.Point K) : L.Closed {x : L.Point K | x * t * x⁻¹ * t⁻¹ = c} := by
      apply closed_of_test
      intro x hx
      apply Point.ext
      apply AlgHom.ext
      intro a
      have h0 := hx (commMap a - algebraMap K A (c.eval a)) fun y hy => by
        rw [map_sub, ← hcomm_eval, hy, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      rw [map_sub, ← hcomm_eval, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h0
      exact h0
    let U : Set (L.Point K) := {x | x * t * x⁻¹ * t⁻¹ = 1}
    let : Finite (π.point (R := K)).ker := hπ.ker_finite
    let : Fintype (π.point (R := K)).ker := Fintype.ofFinite _
    let V : Set (L.Point K) := ⋃ c : {c : (π.point (R := K)).ker // c.val ≠ 1},
      {x : L.Point K | x * t * x⁻¹ * t⁻¹ = c.val}
    have hVclosed : L.Closed V := by
      classical
      have hfin : ∀ (s : Finset {c : (π.point (R := K)).ker // c.val ≠ 1}),
          L.Closed (⋃ c ∈ s, {x : L.Point K | x * t * x⁻¹ * t⁻¹ = c.val}) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using closed_empty L
        | @insert c s _ ih =>
          rw [Finset.set_biUnion_insert]
          exact closed_union (hfiber_closed c.val.val) ih
      have heqV : V = ⋃ c ∈ (Finset.univ : Finset {c : (π.point (R := K)).ker // c.val ≠ 1}),
          {x : L.Point K | x * t * x⁻¹ * t⁻¹ = c.val} := by
        ext z; simp [V]
      rw [heqV]
      exact hfin Finset.univ
    have hcov : (H : Set (L.Point K)) ⊆ U ∪ V := by
      intro x hx
      have hπx : π.point x ∈ W.τ.range := neutral_le (W.τ.range.comap π.point) hx
      have hπt : π.point t ∈ W.τ.range := hSW (hSeq ▸ ⟨t, ht', rfl⟩)
      obtain ⟨w₁, hw₁⟩ := hπx
      obtain ⟨w₂, hw₂⟩ := hπt
      have hker : π.point (x * t * x⁻¹ * t⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hw₁, ← hw₂,
          ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        have h1 : w₁ * w₂ * w₁⁻¹ * w₂⁻¹ = 1 := by
          rw [mul_comm w₁ w₂, mul_assoc w₂, mul_inv_cancel, mul_one, mul_inv_cancel]
        rw [h1, map_one]
      by_cases h1 : x * t * x⁻¹ * t⁻¹ = 1
      · exact Or.inl h1
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨_, hker⟩, h1⟩, rfl⟩)
    have hdisj : (H : Set (L.Point K)) ∩ U ∩ V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨⟨_, hzU⟩, hzV⟩
      obtain ⟨⟨c, hc⟩, hzc⟩ := Set.mem_iUnion.mp hzV
      exact hc (hzc.symm.trans hzU)
    have hHconn : L.Connected (H : Set (L.Point K)) := neutral_connected _
    have h1U : (1 : L.Point K) ∈ U := by simp [U]
    have hHU : (H : Set (L.Point K)) ⊆ U := by
      rcases hHconn.2 U V (hfiber_closed 1) hVclosed hcov hdisj with hU | hV
      · exact hU
      · exfalso
        exact Set.notMem_empty _ (hdisj ▸ (show (1 : L.Point K) ∈ (H : Set (L.Point K)) ∩ U ∩ V from
          ⟨⟨H.one_mem, h1U⟩, hV H.one_mem⟩))
    have hcomm1 : h * t * h⁻¹ * t⁻¹ = 1 := hHU hh
    have hcomm2 : h * t = t * h := by
      calc h * t = (h * t * h⁻¹ * t⁻¹) * (t * h) := by simp [mul_assoc]
        _ = t * h := by rw [hcomm1, one_mul]
    exact hcomm2.symm
  have hHleT : H ≤ T.τ.range := by
    rw [← T.maximal_central_eq redL ht, T.central_top]
    exact subset_neutral hHcomm (neutral_connected _) H.one_mem
  have hHeqT : H = T.τ.range := le_antisymm hHleT hTleH
  have hmap := hπ.neutral_comap_map hWclosed hWconn
  rw [← hmap, hSeq]
  exact congrArg (Subgroup.map π.point) hHeqT

/-- Push a flag of `L` forward along a central isogeny `π : L → G`. -/
def pushFlag (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) : G.Flag :=
  let hT := hπ.push_torus redL redG F.T F.maximal
  { rank := hT.choose
    T := hT.choose_spec.choose
    maximal := hT.choose_spec.choose_spec.1
    plus := F.plus.map π.point
    minus := F.minus.map π.point
    positive := hπ.push_borel F.positive
    negative := hπ.push_borel F.negative
    opposite := by
      rw [hT.choose_spec.choose_spec.2]
      apply le_antisymm
      · rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
        have hker : π.point (x₁⁻¹ * x₂) = 1 := by
          rw [map_mul, map_inv, heq, inv_mul_cancel]
        have hct : x₁⁻¹ * x₂ ∈ F.T.τ.range :=
          center_le_torus redL F.T F.maximal (hπ.central K _ hker)
        have hx₁_minus : x₁ ∈ F.minus := by
          have : x₁ = x₂ * (x₁⁻¹ * x₂)⁻¹ := by simp
          rw [this]
          exact F.minus.mul_mem hx₂ (F.minus.inv_mem (F.torus_minus hct))
        exact ⟨x₁, by rw [← F.opposite]; exact ⟨hx₁, hx₁_minus⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [← F.opposite] at hx
        exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩ }

theorem pushFlag_plus (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    (hπ.pushFlag redL redG F).plus = F.plus.map π.point := rfl

theorem pushFlag_minus (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    (hπ.pushFlag redL redG F).minus = F.minus.map π.point := rfl

theorem pushFlag_torus (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    (hπ.pushFlag redL redG F).T.τ.range = F.T.τ.range.map π.point :=
  (hπ.push_torus redL redG F.T F.maximal).choose_spec.choose_spec.2

/-- Pullback of torus characters from `pushFlag F` to `F`. -/
def characterPull (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    (hπ.pushFlag redL redG F).P →ₗ[ℤ] F.P :=
  let F_G := hπ.pushFlag redL redG F
  (F_G.T.laurent_map (π.point.comp F.T.τ) (fun b => F.T.regular (π.pull b))
    (by
      rintro _ ⟨t, rfl⟩
      rw [hπ.pushFlag_torus redL redG F]
      exact ⟨F.T.τ t, ⟨t, rfl⟩, rfl⟩)).choose

theorem characterPull_spec (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag)
    (t : TorusPoints K F.rank) :
    π.point (F.T.τ t) = (hπ.pushFlag redL redG F).T.τ (pullPoints K (hπ.characterPull redL redG F) t) :=
  ((hπ.pushFlag redL redG F).T.laurent_map (π.point.comp F.T.τ) (fun b => F.T.regular (π.pull b))
    (by
      rintro _ ⟨t, rfl⟩
      rw [hπ.pushFlag_torus redL redG F]
      exact ⟨F.T.τ t, ⟨t, rfl⟩, rfl⟩)).choose_spec.1 t

theorem characterPull_surjective_points (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    Function.Surjective (pullPoints K (hπ.characterPull redL redG F)) := by
  intro u
  have hu : (hπ.pushFlag redL redG F).T.τ u ∈ F.T.τ.range.map π.point := by
    rw [← hπ.pushFlag_torus redL redG F]
    exact ⟨u, rfl⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hu
  refine ⟨t, (hπ.pushFlag redL redG F).T.injective ?_⟩
  rw [← hπ.characterPull_spec redL redG F t, ht]

theorem characterPull_injective (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    Function.Injective (hπ.characterPull redL redG F) := by
  intro x y hxy
  by_contra hne
  obtain ⟨u, hu⟩ := Lattice.separate (K := K) hne
  obtain ⟨t, rfl⟩ := hπ.characterPull_surjective_points redL redG F u
  apply hu
  rw [character_pull, character_pull, hxy]

/-- The dual cocharacter pushforward `F.Y →ₗ[ℤ] (pushFlag F).Y`. -/
def cocharacterPush (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    F.Y →ₗ[ℤ] (hπ.pushFlag redL redG F).Y where
  toFun := dualMap (hπ.characterPull redL redG F)
  map_add' x y := funext fun i => by
    change Lattice.pair (hπ.characterPull redL redG F (unitVector i)) (x + y) =
      Lattice.pair (hπ.characterPull redL redG F (unitVector i)) x +
      Lattice.pair (hπ.characterPull redL redG F (unitVector i)) y
    exact pair_add _ _ _
  map_smul' c x := funext fun i => by
    change Lattice.pair (hπ.characterPull redL redG F (unitVector i)) (c • x) =
      c * Lattice.pair (hπ.characterPull redL redG F (unitVector i)) x
    simp only [Lattice.pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

theorem pushFlag_rank (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    (hπ.pushFlag redL redG F).rank = F.rank := by
  classical
  let w := hπ.characterPull redL redG F
  have hle : (hπ.pushFlag redL redG F).rank ≤ F.rank := by
    have h := LinearMap.finrank_le_finrank_of_injective (hπ.characterPull_injective redL redG F)
    simpa [Module.finrank_pi, Fintype.card_fin] using h
  have hge : F.rank ≤ (hπ.pushFlag redL redG F).rank := by
    by_contra hlt
    push Not at hlt
    let dw := hπ.cocharacterPush redL redG F
    have hnotinj : ¬ Function.Injective dw := by
      intro hinj
      have h := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_fin] at h
      omega
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    obtain ⟨y, hy0, hyne⟩ := hnotinj
    have hex : ∃ i : Fin F.rank, y i ≠ 0 := by
      by_contra! hall
      exact hyne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hker (z : Kˣ) : F.T.τ (cocharacter y z) ∈ (π.point (R := K)).ker := by
      change π.point (F.T.τ (cocharacter y z)) = 1
      rw [hπ.characterPull_spec redL redG F, pull_cochar]
      have hy0' : dualMap (hπ.characterPull redL redG F) y = 0 := hy0
      rw [hy0']
      have hc0 : cocharacter (0 : (hπ.pushFlag redL redG F).Y) z = 1 :=
        funext fun _ => zpow_zero z
      rw [hc0, map_one]
    let : Finite (π.point (R := K)).ker := hπ.ker_finite
    have hfin : Finite (Set.range fun z : Kˣ => z ^ (y i)) := by
      let f : (π.point (R := K)).ker → Kˣ := fun c =>
        if hc : c.val ∈ F.T.τ.range then (MonoidHom.mem_range.mp hc).choose i else 1
      have hsub : Set.range (fun z : Kˣ => z ^ (y i)) ⊆ Set.range f := by
        rintro _ ⟨z, rfl⟩
        refine ⟨⟨F.T.τ (cocharacter y z), hker z⟩, ?_⟩
        have hm : F.T.τ (cocharacter y z) ∈ F.T.τ.range := ⟨cocharacter y z, rfl⟩
        change (if hc : F.T.τ (cocharacter y z) ∈ F.T.τ.range then
          (MonoidHom.mem_range.mp hc).choose i else 1) = z ^ y i
        rw [dite_eq_left hm]
        have heq := F.T.injective (MonoidHom.mem_range.mp hm).choose_spec
        exact congrArg (fun t : TorusPoints K F.rank => t i) heq
      exact Set.Finite.to_subtype ((Set.finite_range f).subset hsub)
    have hsurj : Function.Surjective (fun z : Kˣ => z ^ (y i)) := by
      intro u
      have hpos : 0 < (y i).natAbs := Int.natAbs_pos.mpr hi
      obtain ⟨v, hv⟩ := Lattice.roots_units u hpos
      rcases le_or_gt 0 (y i) with hnn | hneg
      · refine ⟨v, ?_⟩
        dsimp only
        rw [← Int.natAbs_of_nonneg hnn, zpow_natCast, hv]
      · refine ⟨v⁻¹, ?_⟩
        dsimp only
        rw [inv_zpow, ← zpow_neg, ← Int.natAbs_of_nonneg (neg_nonneg.mpr hneg.le),
          Int.natAbs_neg, zpow_natCast, hv]
    have hfinU : Finite Kˣ := by
      rw [Set.range_eq_univ.mpr hsurj] at hfin
      exact Finite.of_equiv _ (Equiv.Set.univ Kˣ)
    let : Finite Kˣ := hfinU
    have hfinK : Finite K := by
      let : Finite (Option Kˣ) := inferInstance
      let emb : K → Option Kˣ := fun k => if hk : k = 0 then none else some (Units.mk0 k hk)
      refine Finite.of_injective emb ?_
      intro a b h
      dsimp only [emb] at h
      split at h <;> split at h
      · exact ‹a = 0›.trans ‹b = 0›.symm
      · cases h
      · cases h
      · exact congrArg Units.val (Option.some.inj h)
    exact not_finite K
  exact le_antisymm hle hge

/-- `π` restricts to a bijection between the positive unipotent radicals of `F` and `pushFlag F`. -/
theorem pushFlag_U_bij (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    Set.BijOn (π.point (R := K)) F.U (hπ.pushFlag redL redG F).U := by
  obtain ⟨dL⟩ := F.data_exists redL
  let F_G := hπ.pushFlag redL redG F
  have hradL : ∀ x, x ∈ F.U ↔ x ∈ F.T.rising dL.twiceRho := fun x =>
    Set.ext_iff.mp (dL.radicals redL).1 x
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨huB, n, hn⟩
    exact ⟨⟨u, huB, rfl⟩, n, by rw [← map_pow, hn, map_one]⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hker : π.point (u₁⁻¹ * u₂) = 1 := by rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hT : u₁⁻¹ * u₂ ∈ F.T.τ.range := center_le_torus redL F.T F.maximal (hπ.central K _ hker)
    have hR : u₁⁻¹ * u₂ ∈ F.T.rising dL.twiceRho :=
      (F.T.rising dL.twiceRho).mul_mem
        ((F.T.rising dL.twiceRho).inv_mem ((hradL u₁).mp hu₁)) ((hradL u₂).mp hu₂)
    have h1 : u₁⁻¹ * u₂ = 1 :=
      Subgroup.mem_bot.mp (by rw [← F.T.rising_inf_torus dL.twiceRho]; exact ⟨hR, hT⟩)
    exact inv_mul_eq_one.mp h1
  · rintro y ⟨⟨g, hgB, rfl⟩, n, hn⟩
    rw [(dL.halves redL).1] at hgB
    obtain ⟨t, ht, u, hu, rfl⟩ := F.T.half_mem.mp hgB
    have huU : u ∈ F.U := (hradL u).mpr hu
    have hπu_mem : π.point u ∈ F_G.U :=
      ⟨⟨u, by rw [(dL.halves redL).1]; exact F.T.rising_half _ hu, rfl⟩,
        by obtain ⟨_, m, hm⟩ := huU; exact ⟨m, by rw [← map_pow, hm, map_one]⟩⟩
    obtain ⟨dG⟩ := F_G.data_exists redG
    have hradG : ∀ x, x ∈ F_G.U ↔ x ∈ F_G.T.rising dG.twiceRho := fun x =>
      Set.ext_iff.mp (dG.radicals redG).1 x
    have hπt_mem : π.point t ∈ F_G.T.rising dG.twiceRho := by
      have htu : π.point t * π.point u ∈ F_G.T.rising dG.twiceRho := by
        rw [← map_mul]
        exact (hradG _).mp ⟨⟨t * u, by rw [(dL.halves redL).1]; exact F.T.half_mem.mpr ⟨t, ht, u, hu, rfl⟩, rfl⟩, n, hn⟩
      have hu' : π.point u ∈ F_G.T.rising dG.twiceRho := (hradG _).mp hπu_mem
      have := (F_G.T.rising dG.twiceRho).mul_mem htu ((F_G.T.rising dG.twiceRho).inv_mem hu')
      simpa [mul_assoc] using this
    have hπt_torus : π.point t ∈ F_G.T.τ.range := by
      rw [hπ.pushFlag_torus redL redG F]
      exact ⟨t, ht, rfl⟩
    have hπt_one : π.point t = 1 :=
      Subgroup.mem_bot.mp (by rw [← F_G.T.rising_inf_torus dG.twiceRho]; exact ⟨hπt_mem, hπt_torus⟩)
    refine ⟨u, huU, ?_⟩
    rw [map_mul, hπt_one, one_mul]

/-- `π` restricts to a bijection between the negative unipotent radicals of `F` and `pushFlag F`. -/
theorem pushFlag_Uminus_bij (redL : L.Reductive) (redG : G.Reductive) (F : L.Flag) :
    Set.BijOn (π.point (R := K)) F.Uminus (hπ.pushFlag redL redG F).Uminus := by
  obtain ⟨dL⟩ := F.data_exists redL
  let F_G := hπ.pushFlag redL redG F
  have hradL : ∀ x, x ∈ F.Uminus ↔ x ∈ F.T.rising (-dL.twiceRho) := fun x =>
    Set.ext_iff.mp (dL.radicals redL).2 x
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨huB, n, hn⟩
    exact ⟨⟨u, huB, rfl⟩, n, by rw [← map_pow, hn, map_one]⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hker : π.point (u₁⁻¹ * u₂) = 1 := by rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hT : u₁⁻¹ * u₂ ∈ F.T.τ.range := center_le_torus redL F.T F.maximal (hπ.central K _ hker)
    have hR : u₁⁻¹ * u₂ ∈ F.T.rising (-dL.twiceRho) :=
      (F.T.rising (-dL.twiceRho)).mul_mem
        ((F.T.rising (-dL.twiceRho)).inv_mem ((hradL u₁).mp hu₁)) ((hradL u₂).mp hu₂)
    have h1 : u₁⁻¹ * u₂ = 1 :=
      Subgroup.mem_bot.mp (by rw [← F.T.rising_inf_torus (-dL.twiceRho)]; exact ⟨hR, hT⟩)
    exact inv_mul_eq_one.mp h1
  · rintro y ⟨⟨g, hgB, rfl⟩, n, hn⟩
    rw [(dL.halves redL).2] at hgB
    obtain ⟨t, ht, u, hu, rfl⟩ := F.T.half_mem.mp hgB
    have huU : u ∈ F.Uminus := (hradL u).mpr hu
    have hπu_mem : π.point u ∈ F_G.Uminus :=
      ⟨⟨u, by rw [(dL.halves redL).2]; exact F.T.rising_half _ hu, rfl⟩,
        by obtain ⟨_, m, hm⟩ := huU; exact ⟨m, by rw [← map_pow, hm, map_one]⟩⟩
    obtain ⟨dG⟩ := F_G.data_exists redG
    have hradG : ∀ x, x ∈ F_G.Uminus ↔ x ∈ F_G.T.rising (-dG.twiceRho) := fun x =>
      Set.ext_iff.mp (dG.radicals redG).2 x
    have hπt_mem : π.point t ∈ F_G.T.rising (-dG.twiceRho) := by
      have htu : π.point t * π.point u ∈ F_G.T.rising (-dG.twiceRho) := by
        rw [← map_mul]
        exact (hradG _).mp ⟨⟨t * u, by rw [(dL.halves redL).2]; exact F.T.half_mem.mpr ⟨t, ht, u, hu, rfl⟩, rfl⟩, n, hn⟩
      have hu' : π.point u ∈ F_G.T.rising (-dG.twiceRho) := (hradG _).mp hπu_mem
      have := (F_G.T.rising (-dG.twiceRho)).mul_mem htu ((F_G.T.rising (-dG.twiceRho)).inv_mem hu')
      simpa [mul_assoc] using this
    have hπt_torus : π.point t ∈ F_G.T.τ.range := by
      rw [hπ.pushFlag_torus redL redG F]
      exact ⟨t, ht, rfl⟩
    have hπt_one : π.point t = 1 :=
      Subgroup.mem_bot.mp (by rw [← F_G.T.rising_inf_torus (-dG.twiceRho)]; exact ⟨hπt_mem, hπt_torus⟩)
    refine ⟨u, huU, ?_⟩
    rw [map_mul, hπt_one, one_mul]

end CentralIsogeny
end
end CharTwo.AffineGroup
