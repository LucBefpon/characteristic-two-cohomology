import CharTwo.SymbolPairHeight
import CharTwo.SymbolRegular
import CharTwo.SymbolStage

/-!
# The two-sided action and its actual height filtration

The right action is pullback by right multiplication. Inversion
interchanges the two regular actions, and the restriction to the
diagonal is conjugation. Bounded two-sided height is consequently
preserved by inversion and bounds the height for conjugation.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  (G : AffineGroup K A)

def rightPull (g : G.Point K) : A →ₐ[K] A := (G.generic * base A g).eval

theorem rightPull_one : G.rightPull (1 : G.Point K) = AlgHom.id K A := by
  rw [rightPull, base_one, mul_one]
  rfl

theorem rightPull_mul (g h : G.Point K) :
    G.rightPull (g*h) = (G.rightPull g).comp (G.rightPull h) := by
  change (G.generic * base A (g*h)).eval =
    (Point.extend (G.rightPull g) (G.generic * base A h)).eval
  have he : Point.extend (G.rightPull g) G.generic = G.generic * base A g := rfl
  rw [map_mul, he, extend_base, base_mul, mul_assoc]

def regularR : Action K (G.Point K) A where
  toFun g := (G.rightPull g).toLinearMap
  map_one' := by rw [rightPull_one]; rfl
  map_mul' g h := by rw [rightPull_mul]; rfl

theorem regular_right (a : A) (g h : G.Point K) :
    G.regular (G.regularR g a) h = G.regular a (h*g) := by
  change (Point.extend h.eval (G.generic * base A g)).eval a = _
  rw [map_mul,extend_base,extend_generic]
  rfl

theorem regular_inv (g : G.Point K) (x : A) : G.σ (G.regularL g x) = G.regularR g (G.σ x) := by
  change (Point.extend G.σ ((base A g)⁻¹ * G.generic)).eval x =
    (G.generic * base A g).eval (G.σ x)
  have he : Point.extend G.σ G.generic = G.generic⁻¹ := rfl
  rw [map_mul, map_inv, extend_base, he, ← Point.inv_eval, mul_inv_rev]

theorem regular_inv' (g : G.Point K) (x : A) : G.σ (G.regularR g x) = G.regularL g (G.σ x) :=
  G.involutive.injective (by rw [G.involutive,regular_inv,G.involutive])

theorem commutesLR : Weights.Commutes G.regularL G.regularR := by
  intro g h x
  change (Point.extend (Arc.leftPull g) (G.generic * base A h)).eval x =
    (Point.extend (G.rightPull h) ((base A g)⁻¹ * G.generic)).eval x
  have hl : Point.extend (Arc.leftPull g) G.generic = (base A g)⁻¹ * G.generic := rfl
  have hr : Point.extend (G.rightPull h) G.generic = G.generic * base A h := rfl
  rw [map_mul,map_mul,map_inv,extend_base,extend_base,hl,hr,mul_assoc]

abbrev biaction : Action K (G.Point K × G.Point K) A := G.commutesLR.both

theorem biaction_apply (g h : G.Point K) (x : A) :
    G.biaction (g,h) x = G.regularL g (G.regularR h x) := rfl

theorem biaction_regular (x : A) (g h z : G.Point K) :
    G.regular (G.biaction (g,h) x) z = G.regular x (g⁻¹*z*h) := by
  rw [biaction_apply,regular_left,regular_right]

theorem diagonal_biaction (g : G.Point K) (x : A) :
    G.diagonal g x = G.biaction (g,g) x := by
  change ((base A g)⁻¹ * G.generic * base A g).eval x =
    (Point.extend (Arc.leftPull g) (G.generic * base A g)).eval x
  rw [map_mul,extend_base]
  rfl

theorem biaction_inv (g : G.Point K × G.Point K) (x : A) :
    G.σ (G.biaction g x) = G.biaction g.swap (G.σ x) := by
  change G.σ (G.regularL g.1 (G.regularR g.2 x)) = G.regularL g.2 (G.regularR g.1 (G.σ x))
  rw [regular_inv,regular_inv',G.commutesLR]

/-- Regularity of each matrix coefficient for right translation. -/
theorem right_matrix (e : A →ₗ[K] K) (a : A) :
    (fun g => e (G.regularR g⁻¹ a)) ∈ G.regular.toLinearMap.range := by
  let f := e.comp G.σ.toLinearMap
  refine ⟨(Dual.ofLin G f).op (G.σ a), ?_⟩
  funext g
  change G.regular _ g = e _
  rw [op_regular]
  change e (G.σ (G.regularL g⁻¹ (G.σ a))) = _
  rw [regular_inv,G.involutive]

variable {G} {W : Weights K (G.Point K) Λ} (d : W.Split G.regularL)

include d in
theorem right_split : W.Split G.regularR :=
  d.image G.σ.toLinearMap (fun t _ => G.regular_inv t) G.involutive.surjective

theorem proj_right (i : Λ) (x : A) :
    G.σ (d.proj i x) = (right_split d).proj i (G.σ x) :=
  d.natural (right_split d) G.σ.toLinearMap (fun t _ => G.regular_inv t) i x

theorem proj_left (i : Λ) (x : A) :
    G.σ ((right_split d).proj i x) = d.proj i (G.σ x) :=
  (right_split d).natural d G.σ.toLinearMap (fun t _ => G.regular_inv' t) i x

theorem right_weight {i : Λ} {x : A} (hx : x ∈ W.eig G.regularR i) :
    G.σ x ∈ W.eig G.regularL i := by
  intro t ht
  rw [← G.regular_inv',(W.mem_eig _).mp hx t ht,map_smul]

theorem right_raises (up : d.Raises) : (right_split d).Raises := by
  intro u hu i x hx j hj
  apply G.involutive.injective
  rw [proj_left d, map_sub, regular_inv', up u hu _ _ (right_weight hx) j hj, map_zero]

theorem right_lowers (down : d.Lowers) : (right_split d).Lowers := by
  intro u hu i x hx j hj
  apply G.involutive.injective
  rw [proj_left d, map_sub, regular_inv', down u hu _ _ (right_weight hx) j hj, map_zero]

variable (h : W.UnitLaws)

include d in
theorem bi_split : (Weights.pair h).Split G.biaction :=
  G.commutesLR.split h d (right_split d)

theorem bi_raises (up : d.Raises) : (bi_split d h).Raises :=
  G.commutesLR.raises h d (right_split d) up (right_raises d up)

theorem bi_lowers (down : d.Lowers) : (bi_split d h).Lowers :=
  G.commutesLR.lowers h d (right_split d) down (right_lowers d down)

theorem bi_proj_inv (i : Λ × Λ) (x : A) :
    G.σ ((bi_split d h).proj i x) = (bi_split d h).proj i.swap (G.σ x) := by
  rw [G.commutesLR.proj_apply h d (right_split d),proj_right d,proj_left d,
    G.commutesLR.proj_apply h d (right_split d), G.commutesLR.proj_both d (right_split d)]
  rfl

theorem bi_inv {m : ℤ} {a : A} (ha : a ∈ (bi_split d h).level m) :
    G.σ a ∈ (bi_split d h).level m := by
  intro g i hi
  have hj : m < (Weights.pair h).ht i.swap := by
    change m < W.ht i.2 + W.ht i.1
    rw [add_comm]
    exact hi
  have hz := congrArg G.σ (ha g.swap i.swap hj)
  rw [bi_proj_inv d h, Prod.swap_swap, G.biaction_inv, Prod.swap_swap, map_zero] at hz
  exact hz

theorem bi_exhaust (x : A) : ∃ n, x ∈ (bi_split d h).level (heightCut n) := by
  obtain ⟨m,hm⟩ := regularL_exhaust d x
  obtain ⟨n,hn⟩ := regularL_exhaust d (G.σ x)
  have hr := d.level_map (right_split d) G.σ.toLinearMap G.regular_inv hn
  change G.σ (G.σ x) ∈ _ at hr
  rw [G.involutive] at hr
  exact ⟨m+n,(bi_split d h).level_mono
    (show heightCut m + heightCut n ≤ heightCut (m+n) by unfold heightCut; omega)
    (G.commutesLR.level_product h d (right_split d) hm hr)⟩

def biStage (n : ℕ) : Stage G.σ.toLinearMap where
  space := (bi_split d h).level (heightCut n)
  invariant _ hx := bi_inv d h hx

end
end CharTwo.AffineGroup
