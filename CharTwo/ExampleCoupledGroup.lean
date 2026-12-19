import CharTwo.ExampleCoupledFlat

/-!
# The coupled quotient group `G = (SL₂ × SL₂) / μ₂^diag` and its morphisms

We restrict the Hopf algebra of `SL₂ × SL₂` to `Coupled.Coord K`,
constructing `Coupled.group K`, the central quotient morphism
`π : SL₂ × SL₂ → G` with exact scheme kernel `μ₂^diag` on all
commutative test rings, fppf local lifting, and the quotient
morphism `toAdj : G → PGL₂ × PGL₂`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Algebra.TensorProduct

local notation "tmap" => Algebra.TensorProduct.map

variable (K : Type) [Field K]

abbrev gLeft (g : GenIdx) (k : Fin 2) : GenIdx := (g.1, (g.2.1, k))
abbrev gRight (g : GenIdx) (k : Fin 2) : GenIdx := (g.1, (k, g.2.2))
abbrev gFlip (g : GenIdx) : GenIdx := (g.1, PGL2.flip g.2)

theorem delta_gen (g : GenIdx) :
    (S2 K).Δ (gen K g) =
      gen K (gLeft g 0) ⊗ₜ[K] gen K (gRight g 0) +
      gen K (gLeft g 1) ⊗ₜ[K] gen K (gRight g 1) := by
  rcases g with ⟨k, i⟩
  fin_cases k
  · change (S2 K).Δ (SL2.entry K i.1 i.2 ⊗ₜ[K] (1 : SL2.Coord K)) = _
    rw [prodGroup_delta_left, show SL2.entry K i.1 i.2 = PGL2.x K i from rfl,
      PGL2.delta_entry, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    rfl
  · change (S2 K).Δ ((1 : SL2.Coord K) ⊗ₜ[K] SL2.entry K i.1 i.2) = _
    rw [prodGroup_delta_right, show SL2.entry K i.1 i.2 = PGL2.x K i from rfl,
      PGL2.delta_entry, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    rfl

def qTerm (g h : GenIdx) (k l : Fin 2) : Coord K ⊗[K] Coord K :=
  q K (gLeft g k) (gLeft h l) ⊗ₜ[K] q K (gRight g k) (gRight h l)

def qFour (g h : GenIdx) : Coord K ⊗[K] Coord K :=
  (qTerm K g h 0 0 + qTerm K g h 0 1) + (qTerm K g h 1 0 + qTerm K g h 1 1)

theorem delta_four (g h : GenIdx) :
    (S2 K).Δ (incl K (q K g h)) = tmap (incl K) (incl K) (qFour K g h) := by
  rw [incl_q, map_mul, delta_gen, delta_gen, add_mul, mul_add, mul_add]
  simp only [qFour, qTerm, map_add, Algebra.TensorProduct.map_tmul, incl_q]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (tmul_mul_tmul _ _ _ _) (tmul_mul_tmul _ _ _ _))
    (congrArg₂ (· + ·) (tmul_mul_tmul _ _ _ _) (tmul_mul_tmul _ _ _ _))

theorem delta_exists (z : Coord K) :
    ∃ w : Coord K ⊗[K] Coord K, (S2 K).Δ (incl K z) = tmap (incl K) (incl K) w := by
  induction z using q_induction K with
  | gen_case g h => exact ⟨qFour K g h, delta_four K g h⟩
  | scalar r =>
    refine ⟨algebraMap K (Coord K ⊗[K] Coord K) r, ?_⟩
    rw [(incl K).commutes, (S2 K).Δ.commutes, (tmap (incl K) (incl K)).commutes]
  | add a b ha hb =>
    obtain ⟨wa, hwa⟩ := ha
    obtain ⟨wb, hwb⟩ := hb
    exact ⟨wa + wb, by rw [map_add, map_add, map_add, hwa, hwb]⟩
  | mul a b ha hb =>
    obtain ⟨wa, hwa⟩ := ha
    obtain ⟨wb, hwb⟩ := hb
    exact ⟨wa * wb, by rw [map_mul, map_mul, map_mul, hwa, hwb]⟩

variable [CharP K 2]

def projectLin : A2 K →ₗ[K] Coord K := (project K).restrictScalars K

def projTensor : A2 K ⊗[K] A2 K →ₗ[K] Coord K ⊗[K] Coord K :=
  TensorProduct.map (projectLin K) (projectLin K)

theorem projTensor_tmap (w : Coord K ⊗[K] Coord K) :
    projTensor K (tmap (incl K) (incl K) w) = w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul]
    change project K (incl K a) ⊗ₜ[K] project K (incl K b) = a ⊗ₜ[K] b
    rw [project_incl, project_incl]

theorem tmap_incl_injective : Function.Injective (tmap (incl K) (incl K)) :=
  Function.LeftInverse.injective (projTensor_tmap K)

def deltaFun (z : Coord K) : Coord K ⊗[K] Coord K :=
  projTensor K ((S2 K).Δ (incl K z))

theorem incl_deltaFun (z : Coord K) :
    (S2 K).Δ (incl K z) = tmap (incl K) (incl K) (deltaFun K z) := by
  obtain ⟨w, hw⟩ := delta_exists K z
  rw [deltaFun, hw, projTensor_tmap]

def delta : Coord K →ₐ[K] Coord K ⊗[K] Coord K where
  toFun := deltaFun K
  map_one' := tmap_incl_injective K (by
    rw [← incl_deltaFun]
    change (S2 K).Δ (1 : A2 K) = tmap (incl K) (incl K) 1
    rw [map_one, map_one])
  map_mul' a b := tmap_incl_injective K (by
    rw [← incl_deltaFun]
    change (S2 K).Δ (incl K a * incl K b) = tmap (incl K) (incl K) (deltaFun K a * deltaFun K b)
    rw [map_mul, map_mul, ← incl_deltaFun, ← incl_deltaFun])
  map_zero' := tmap_incl_injective K (by
    rw [← incl_deltaFun]
    change (S2 K).Δ (0 : A2 K) = tmap (incl K) (incl K) 0
    rw [map_zero, map_zero])
  map_add' a b := tmap_incl_injective K (by
    rw [← incl_deltaFun]
    change (S2 K).Δ (incl K a + incl K b) = tmap (incl K) (incl K) (deltaFun K a + deltaFun K b)
    rw [map_add, map_add, ← incl_deltaFun, ← incl_deltaFun])
  commutes' r := tmap_incl_injective K (by
    rw [← incl_deltaFun, (incl K).commutes, (S2 K).Δ.commutes, (tmap (incl K) (incl K)).commutes])

theorem incl_delta (z : Coord K) :
    (S2 K).Δ (incl K z) = tmap (incl K) (incl K) (delta K z) :=
  incl_deltaFun K z

theorem sigma_gen (g : GenIdx) : (S2 K).σ (gen K g) = gen K (gFlip g) := by
  rcases g with ⟨k, i⟩
  fin_cases k
  · change (S2 K).σ (PGL2.x K i ⊗ₜ[K] (1 : SL2.Coord K)) = _
    rw [prodGroup_sigma_tmul, map_one, PGL2.sigma_entry]
    rfl
  · change (S2 K).σ ((1 : SL2.Coord K) ⊗ₜ[K] PGL2.x K i) = _
    rw [prodGroup_sigma_tmul, map_one, PGL2.sigma_entry]
    rfl

theorem sigma_mem (z : Coord K) : (S2 K).σ (incl K z) ∈ even K := by
  induction z using q_induction K with
  | gen_case g h => rw [incl_q, map_mul, sigma_gen, sigma_gen]; exact q_mem K _ _
  | scalar r => rw [(incl K).commutes, (S2 K).σ.commutes]; exact (even K).algebraMap_mem _
  | add a b ha hb => rw [map_add, map_add]; exact (even K).add_mem ha hb
  | mul a b ha hb => rw [map_mul, map_mul]; exact (even K).mul_mem ha hb

def sigma : Coord K →ₐ[K] Coord K where
  toFun z := ⟨(S2 K).σ (incl K z), sigma_mem K z⟩
  map_one' := Coord.ext K (by change (S2 K).σ 1 = 1; exact map_one _)
  map_mul' _ _ := Coord.ext K (by change (S2 K).σ (_ * _) = _; exact map_mul _ _ _)
  map_zero' := Coord.ext K (by change (S2 K).σ 0 = 0; exact map_zero _)
  map_add' _ _ := Coord.ext K (by change (S2 K).σ (_ + _) = _; exact map_add _ _ _)
  commutes' r := Coord.ext K (by
    change (S2 K).σ (incl K (algebraMap K (Coord K) r)) = incl K (algebraMap K (Coord K) r)
    rw [(incl K).commutes, (S2 K).σ.commutes])

/-- The coupled central quotient `G = (SL₂ × SL₂) / μ₂^diag`. -/
def group : AffineGroup K (Coord K) :=
  PGL2.hopfSub (S2 K) (incl K) (incl_injective K) (delta K) (sigma K)
    (incl_delta K) (fun _ => rfl)

/-- The central quotient morphism `π : SL₂ × SL₂ → G`. -/
def projection : (S2 K).Hom (group K) := AffineGroup.Hom.ofComul (incl K) (incl_delta K)

theorem projection_pull : (projection K).pull = incl K := rfl

theorem delta_q (g h : GenIdx) : (group K).Δ (q K g h) = qFour K g h :=
  tmap_incl_injective K ((incl_delta K (q K g h)).symm.trans (delta_four K g h))

theorem sigma_q (g h : GenIdx) : (group K).σ (q K g h) = q K (gFlip g) (gFlip h) := by
  apply incl_injective K
  change (S2 K).σ (incl K (q K g h)) = _
  rw [incl_q, map_mul, sigma_gen, sigma_gen, incl_q]

theorem counit_q (g h : GenIdx) :
    (group K).ε (q K g h) = (S2 K).ε (gen K g) * (S2 K).ε (gen K h) :=
  map_mul (S2 K).ε (gen K g) (gen K h)

/-- The product adjoint group `PGL₂ × PGL₂` and the quotient morphisms
`SL₂ × SL₂ → G → PGL₂ × PGL₂`. -/
abbrev Adj := prodGroup (PGL2.group K) (PGL2.group K)

def adjProj : (S2 K).Hom (Adj K) := prodHom (PGL2.projection K) (PGL2.projection K)

private theorem toAdj_comul (z : BAdj K) :
    (group K).Δ (adjIncl K z) = tmap (adjIncl K) (adjIncl K) ((Adj K).Δ z) := by
  apply tmap_incl_injective K
  have h1 := (adjProj K).comul z
  have h2 : (adjProj K).pull = (incl K).comp (adjIncl K) := AlgHom.ext fun _ => rfl
  rw [h2, AlgHom.comp_apply] at h1
  change tmap (incl K) (incl K) (delta K (adjIncl K z)) = _
  rw [← incl_delta, h1]
  generalize (Adj K).Δ z = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    rfl

def toAdj : (group K).Hom (Adj K) :=
  AffineGroup.Hom.ofComul (adjIncl K) (toAdj_comul K)

theorem toAdj_pull : (toAdj K).pull = adjIncl K := rfl

theorem toAdj_comp_projection : (toAdj K).comp (projection K) = adjProj K :=
  AffineGroup.Hom.ext (AlgHom.ext fun _ => rfl)

section Fibers

variable {R : Type} [CommRing R] [Algebra K R]

theorem point_q (z : (S2 K).Point R) (g h : GenIdx) :
    ((projection K).point z).eval (q K g h) = z.eval (gen K g) * z.eval (gen K h) :=
  map_mul z.eval (gen K g) (gen K h)

/-- Two `R`-points of `SL₂ × SL₂` have the same image in `G` if and only if
they differ by a unique diagonal central scalar `t ∈ R` with `t² = 1`. -/
theorem same_fiber (z w : (S2 K).Point R) :
    (projection K).point z = (projection K).point w ↔
    ∃! t : R, t ^ 2 = 1 ∧ ∀ g : GenIdx, w.eval (gen K g) = t * z.eval (gen K g) := by
  constructor
  · intro h
    have hq (g₁ g₂ : GenIdx) :
        w.eval (gen K g₁) * w.eval (gen K g₂) = z.eval (gen K g₁) * z.eval (gen K g₂) := by
      rw [← point_q, ← point_q, h]
    let ia1 : GenIdx := (0, (0, 0))
    let ib1 : GenIdx := (0, (0, 1))
    let ic1 : GenIdx := (0, (1, 0))
    let ie1 : GenIdx := (0, (1, 1))
    let t := w.eval (gen K ia1) * z.eval (gen K ie1) - w.eval (gen K ib1) * z.eval (gen K ic1)
    have hd : z.eval (gen K ia1) * z.eval (gen K ie1) -
        z.eval (gen K ib1) * z.eval (gen K ic1) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact (congrArg z.eval (det1 K)).trans (map_one z.eval)
    have hd' : w.eval (gen K ia1) * w.eval (gen K ie1) -
        w.eval (gen K ib1) * w.eval (gen K ic1) = 1 := by
      rw [hq, hq, hd]
    have hw (g : GenIdx) : w.eval (gen K g) = t * z.eval (gen K g) := by
      dsimp only [t]
      rw [sub_mul, mul_assoc, mul_assoc, ← hq, ← hq, ← mul_assoc, ← mul_assoc, ← sub_mul,
        hd', one_mul]
    have he (r : R) (hr : ∀ g, w.eval (gen K g) = r * z.eval (gen K g)) : r = t := by
      dsimp only [t]
      rw [hr, hr, mul_assoc, mul_assoc, ← mul_sub, hd, mul_one]
    refine ⟨t, ⟨?_, hw⟩, fun r hr => he r hr.2⟩
    have e := hd'
    rw [hw, hw, hw, hw, mul_mul_mul_comm, mul_mul_mul_comm t (z.eval (gen K ib1)),
      ← mul_sub, hd, mul_one] at e
    exact (pow_two _).trans e
  · rintro ⟨t, ⟨ht, he⟩, _⟩
    apply Point.ext
    apply hom_ext
    intro g₁ g₂
    rw [point_q, point_q, he, he, mul_mul_mul_comm t, ← pow_two, ht, one_mul]

/-- The exact scheme kernel of `π : SL₂ × SL₂ → G` on every commutative
`K`-algebra `R` is the diagonal `μ₂`. -/
theorem kernel (z : (S2 K).Point R) :
    (projection K).point z = 1 ↔
    ∃! t : R, t ^ 2 = 1 ∧
      (∀ i j : Fin 2, (pointsS2 K R z).1 i j = t * (1 : SL2.Mat R) i j) ∧
      (∀ i j : Fin 2, (pointsS2 K R z).2 i j = t * (1 : SL2.Mat R) i j) := by
  rw [← map_one ((projection K).point (R := R)), eq_comm, same_fiber]
  have h1 (i j : Fin 2) :
      (1 : (S2 K).Point R).eval (x1 K (i, j)) = (1 : SL2.Mat R) i j := by
    rw [← pointsS2_fst, map_one]; rfl
  have h2 (i j : Fin 2) :
      (1 : (S2 K).Point R).eval (x2 K (i, j)) = (1 : SL2.Mat R) i j := by
    rw [← pointsS2_snd, map_one]; rfl
  have hgen (t : R) :
      (∀ g : GenIdx, z.eval (gen K g) = t * (1 : (S2 K).Point R).eval (gen K g)) ↔
      ((∀ i j : Fin 2, (pointsS2 K R z).1 i j = t * (1 : SL2.Mat R) i j) ∧
       (∀ i j : Fin 2, (pointsS2 K R z).2 i j = t * (1 : SL2.Mat R) i j)) := by
    constructor
    · intro h
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · rw [pointsS2_fst, ← h1]; exact h (0, (i, j))
      · rw [pointsS2_snd, ← h2]; exact h (1, (i, j))
    · rintro ⟨hf, hs⟩ ⟨k, ⟨i, j⟩⟩
      fin_cases k
      · change z.eval (x1 K (i, j)) = t * (1 : (S2 K).Point R).eval (x1 K (i, j))
        rw [← pointsS2_fst, h1]; exact hf i j
      · change z.eval (x2 K (i, j)) = t * (1 : (S2 K).Point R).eval (x2 K (i, j))
        rw [← pointsS2_snd, h2]; exact hs i j
  simp only [hgen]

/-- Equivalent kernel characterization using `rootsOfUnity 2 R`. -/
theorem kernel_rootsOfUnity (z : (S2 K).Point R) :
    (projection K).point z = 1 ↔
    ∃! t : rootsOfUnity 2 R,
      (∀ i j : Fin 2, (pointsS2 K R z).1 i j = ((t : Rˣ) : R) * (1 : SL2.Mat R) i j) ∧
      (∀ i j : Fin 2, (pointsS2 K R z).2 i j = ((t : Rˣ) : R) * (1 : SL2.Mat R) i j) := by
  rw [kernel]
  constructor
  · rintro ⟨t, ⟨ht, h1, h2⟩, huniq⟩
    let u : Rˣ := ⟨t, t, (pow_two t).symm.trans ht, (pow_two t).symm.trans ht⟩
    let r : rootsOfUnity 2 R := ⟨u, (mem_rootsOfUnity 2 u).mpr (Units.ext ht)⟩
    refine ⟨r, ⟨h1, h2⟩, fun s ⟨hs1, hs2⟩ => ?_⟩
    have hs2' : (((s : Rˣ) : R)) ^ 2 = 1 := by
      have hm := (mem_rootsOfUnity 2 (s : Rˣ)).mp s.prop
      exact (Units.val_pow_eq_pow_val (s : Rˣ) 2).symm.trans (congrArg Units.val hm)
    have heq : ((s : Rˣ) : R) = t := huniq ((s : Rˣ) : R) ⟨hs2', hs1, hs2⟩
    exact Subtype.ext (Units.ext heq)
  · rintro ⟨r, ⟨h1, h2⟩, huniq⟩
    have hr2 : (((r : Rˣ) : R)) ^ 2 = 1 := by
      have hm := (mem_rootsOfUnity 2 (r : Rˣ)).mp r.prop
      exact (Units.val_pow_eq_pow_val (r : Rˣ) 2).symm.trans (congrArg Units.val hm)
    refine ⟨((r : Rˣ) : R), ⟨hr2, h1, h2⟩, fun t ⟨ht, ht1, ht2⟩ => ?_⟩
    let u : Rˣ := ⟨t, t, (pow_two t).symm.trans ht, (pow_two t).symm.trans ht⟩
    let s : rootsOfUnity 2 R := ⟨u, (mem_rootsOfUnity 2 u).mpr (Units.ext ht)⟩
    exact congrArg (fun x : rootsOfUnity 2 R => ((x : Rˣ) : R)) (huniq s ⟨ht1, ht2⟩)

theorem point_injective [IsReduced R] :
    Function.Injective ((projection K).point (R := R)) := by
  intro z w e
  obtain ⟨t, ⟨ht, he⟩, _⟩ := (same_fiber K z w).mp e
  have ht' : t + 1 = 0 := IsNilpotent.eq_zero
    ⟨2, by rw [AffineGroup.add_sq K, ht, one_pow, twice K]⟩
  have he' : t = 1 := add_right_cancel (ht'.trans (twice K (1 : R)).symm)
  apply Point.ext
  apply hom_ext_S2
  · intro i
    exact (show w.eval (gen K (0, i)) = z.eval (gen K (0, i)) by rw [he, he', one_mul]).symm
  · intro i
    exact (show w.eval (gen K (1, i)) = z.eval (gen K (1, i)) by rw [he, he', one_mul]).symm

/-- Every `R`-point of `G` lifts to `SL₂ × SL₂` over a faithfully flat,
finitely presented extension of `R`. -/
theorem local_lift (z : (group K).Point R) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra K W) (_ : Algebra R W)
      (_ : IsScalarTower K R W) (_ : Algebra.FinitePresentation R W),
      PGL2.FaithfulTensor R W ∧ ∃ y : (S2 K).Point W,
        (projection K).point y = Point.extend (IsScalarTower.toAlgHom K R W) z := by
  let := presented K
  obtain ⟨W, c, b, a, t, f, h, g, hg⟩ :=
    PGL2.extension (elt K) (coeff K) (dual_frame K) (project_one K) z.eval
  exact ⟨W, c, b, a, t, f, h, ⟨g⟩, Point.ext hg⟩

end Fibers
end
end CharTwo.Coupled
