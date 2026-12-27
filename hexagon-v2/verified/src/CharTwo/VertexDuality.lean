import CharTwo.VertexDualPair

/-!
# Canonical generator from a symmetric free presentation

Construct test multipliers with prescribed pairing coordinates, and use
them to prove the opposite nondegeneracy of the local pairing. Reflexivity
of each homogeneous piece of the ring then gives actual generation of
the graded dual in every integer degree.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular MvPolynomial
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m n : ℕ} {i p : ℤ} {x y : R}
    [Fintype σ] [Fintype B] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (M : Model U r Finset.univ d n) (P : Presentation K (Degree U) d w r g)
    (G : Grading (algebraMap K R) (Degree U)) {b : B} {τ : B ≃ B}

include P G in
theorem finite_degree (q : ℤ) : Module.Finite K (U.space q) := by
  let f := weight (σ := σ) d w
  let := Transfer.finite_slice (σ := σ) P.pos w q.toNat
  have : Module.Finite K (Transfer.space K f q.toNat (word r g)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := Transfer.space K f q.toNat (word r g))
  exact fun _ hx => Transfer.pure_mem_space G (P.term G) P.spanning hx (Int.self_le_toNat q)

theorem trace_coordinate {l : B} {a c : σ →₀ ℕ} (he : a+c = corner σ m)
    (hy : P.pairing b τ y = word r g (l,c)) :
    trace P b m (y*x) = (P.coord (τ l) x).coeff a := by
  classical
  have ht (k : B) : P.coord b (y*g k) = if k = τ l then monomial c 1 else 0 := by
    obtain ⟨k,rfl⟩ := τ.surjective k
    rw [← P.pairing_apply,hy,P.coord_word]
    simp only [Equiv.apply_eq_iff_eq]
  have hc : P.coord b (y*x) = P.coord (τ l) x * monomial c 1 := by
    conv_lhs => rw [← P.combine_coord x]
    change P.coord b (y * ∑ j, aeval r (P.coord j x) * g j) = _
    rw [Finset.mul_sum,map_sum,Finset.sum_eq_single (τ l)]
    · rw [mul_left_comm,P.coord_mul_eval,ht,ite_eq_left rfl]
    · intro k _ hk
      rw [mul_left_comm,P.coord_mul_eval,ht,ite_eq_right hk,mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  rw [trace_apply,hc,← he,coeff_mul_monomial,mul_one]

variable [IsDomain R]

include G in
theorem pairing_reflects (ht : ∀ j, w j + w (τ j) = w b)
    (hy : P.pairing b τ y ∈ U.space i) : y ∈ U.space i := by
  have eq : G.proj i (P.pairing b τ y) = P.pairing b τ (G.proj i y) := by
    obtain ⟨T,hT⟩ := G.decompose y
    rw [← hT,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [G.on_pure (P.pairing_grade G ht (G.homogeneous q y)),G.on_pure (G.homogeneous q y)]
    split
    · rfl
    · exact (map_zero _).symm
  rw [G.fixed hy] at eq
  exact (G.fixed_iff _ _).mp (P.pairing_injective b τ eq.symm)

theorem flip_injective (ht : ∀ j, w j + w (τ j) = w b) (hp : (w b : ℤ)+p=(d : ℤ)*n)
    (i : ℤ) : Function.Injective (generatorMap (generator M P G b p) i).flip := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨m,hm,x,hx,rfl⟩ := localClass_onto M P G z
  apply localClass_zero
  apply power_of_coeff_zero P
  intro k a ha
  obtain ⟨l,rfl⟩ := τ.surjective k
  by_contra hn
  have he := P.coord_grade G hx (τ l) a hn
  let c := corner σ m - a
  have hac : a+c = corner σ m := add_tsub_cancel_of_le (corner_le ha)
  have hd := complement_degree M.card hm hac d
  obtain ⟨y,hy⟩ := P.pairing_surjective G ht (word r g (l,c))
  have hw : y ∈ U.space i := by
    apply pairing_reflects P G ht
    have hh : (weight d w ((l,c) : Key σ B) : ℤ) = i := by
      have := ht l
      simp only [weight,Nat.cast_add,Nat.cast_mul]
      omega
    rw [hy,← hh]
    exact P.term G _
  apply hn
  have h := DFunLike.congr_fun hz (⟨y,hw⟩ : U.space i)
  change generatorMap (generator M P G b p) i ⟨y,hw⟩ (localClass M P G hx) = 0 at h
  rwa [generator_apply M P G b hm,trace_coordinate P hac hy] at h

theorem generates (ht : ∀ j, w j + w (τ j) = w b) (hp : (w b : ℤ)+p=(d : ℤ)*n) :
    Generates (generator M P G b p) := by
  intro i
  refine ⟨generator_injective M P G b hp i,?_⟩
  let := finite_degree P G i
  intro t
  obtain ⟨a,rfl⟩ := LinearMap.dualMap_surjective_of_injective (flip_injective M P G ht hp i) t
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K (U.space i)).surjective a
  exact ⟨x,rfl⟩

include P G in
theorem canonical [CharP K 2] (ht : ∀ j, w j + w (τ j) = w b)
    (hp : (w b : ℤ)+p=(d : ℤ)*Fintype.card σ) :
    ∃ e : Omega U (Fintype.card σ) p, Generates e :=
  ⟨_,generates (fullModel P G) P G ht hp⟩

end CharTwo.Vertex.Duality
