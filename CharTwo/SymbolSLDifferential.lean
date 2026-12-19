import CharTwo.SymbolSLCotangent

/-!
# The differential and the degree-two boundary in the SL₂ calculation

The trace relation determines the actual initial form of the additive
norm of a diagonal entry. The inversion differential identifies this
form with the differential of its degree-one symbol.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] coord_char

abbrev init {n : ℕ} (x : Coord K) (hx : x ∈ (group K).m^n) :=
  (group K).initial (reductive K).smooth x hx

theorem init_eq {n : ℕ} {x y : Coord K} {hx : x ∈ (group K).m^n} {hy : y ∈ (group K).m^n}
    (he : x = y) : init K x hx = init K y hy :=
  congrArg ((group K).adicIso (reductive K).smooth) (term_congr _ he)

theorem init_mod {n : ℕ} {x y : Coord K} {hx : x ∈ (group K).m^n} {hy : y ∈ (group K).m^n}
    (he : x - y ∈ (group K).m^(n+1)) : init K x hx = init K y hy :=
  congrArg ((group K).adicIso (reductive K).smooth)
    ((term_eq_iff (adic (group K).m) hx hy).mpr he)

theorem init_add {n : ℕ} {x y : Coord K} (hx : x ∈ (group K).m^n) (hy : y ∈ (group K).m^n) :
    init K (x+y) (add_mem hx hy) = init K x hx + init K y hy :=
  (congrArg ((group K).adicIso (reductive K).smooth)
    (term_add (adic (group K).m) hx hy).symm).trans (map_add _ _ _)

theorem init_mul {n m : ℕ} {x y : Coord K} (hx : x ∈ (group K).m^n) (hy : y ∈ (group K).m^m) :
    init K (x*y) (mul_pow_mem hx hy) = init K x hx * init K y hy :=
  (group K).initial_mul (reductive K).smooth hx hy

theorem init_zero {n : ℕ} {x : Coord K} (hx : x ∈ (group K).m^n) :
    init K x hx = 0 ↔ x ∈ (group K).m^(n+1) :=
  (group K).initial_zero_iff (reductive K).smooth hx

theorem init_d {n : ℕ} {x : Coord K} (hx : x ∈ (group K).m^n) :
    (group K).polyD.d (init K x hx) =
      init K (x+(group K).σ x) ((group K).inversion_raises hx) :=
  (group K).inversion_d (reductive K).smooth hx

omit [CharP K 2] in theorem order_one {x : Coord K} (hx : x ∈ (group K).m) : x ∈ (group K).m^1 := by
  rwa [pow_one]

theorem off_cycle (i : Fin 2) :
    (group K).polyD.d ((group K).linearJet (off K i)) = 0 := by
  have hx := order_one K (off_mem K i)
  rw [← jet_initial K hx,init_d K hx]
  apply (init_zero K _).mpr
  rw [σ_off,twice K (off K i)]
  exact zero_mem _

theorem d_u : (group K).polyD.d (u K) = 0 := off_cycle K 0
theorem d_v : (group K).polyD.d (v K) = 0 := off_cycle K 1

theorem trace_order : t K ∈ (group K).m^2 := by
  rw [← trace_transfer K]
  exact (group K).transfer_mem_sq (a K)

theorem trace_mod_three :
    t K - (δ K * δ K + b K * c K) ∈ (group K).m^3 := by
  have h₁ : δ K * δ K + b K * c K = a K * t K := by
    rw [δ,CharTwo.sub_eq_add,← pow_two,trace_relation]
  rw [h₁,← one_sub_mul,CharTwo.sub_eq_add,add_comm,← CharTwo.sub_eq_add]
  exact mul_pow_mem (order_one K (δ_mem K)) (trace_order K)

theorem trace_initial : init K (t K) (trace_order K) = h K ^ 2 + u K * v K := by
  have hz := order_one K (δ_mem K)
  have hb := order_one K (b_mem K)
  have hc := order_one K (c_mem K)
  refine (init_mod K (hy := add_mem (mul_pow_mem hz hz) (mul_pow_mem hb hc))
    (trace_mod_three K)).trans ?_
  rw [init_add K (mul_pow_mem hz hz) (mul_pow_mem hb hc),init_mul K hz hz,init_mul K hb hc,pow_two]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (h_initial K hz) (h_initial K hz))
    (congrArg₂ (· * ·) (jet_initial K hb) (jet_initial K hc))

theorem d_h : (group K).polyD.d (h K) = h K ^ 2 + u K * v K := by
  have hz := order_one K (δ_mem K)
  rw [← h_initial K hz,init_d K hz,h_initial K hz]
  exact (init_eq K (δ_transfer K)).trans (trace_initial K)

theorem quadratic_ne : h K ^ 2 + u K * v K ≠ 0 := by
  intro he
  have h₀ := congrArg (atMatrix K ![(1:K),0,0]) he
  rw [map_add,map_pow,map_mul,atMatrix_h,atMatrix_u,atMatrix_v,map_zero] at h₀
  simp at h₀

theorem trace_exact : t K ∉ (group K).m^3 := by
  intro h₃
  exact quadratic_ne K ((trace_initial K).symm.trans ((init_zero K _).mpr h₃))

end
end CharTwo.SL2
