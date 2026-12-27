import CharTwo.VertexGorenstein
import CharTwo.VertexWeightedSystem

/-!
# Symmetry of the shifts from an Artinian pairing

The matrix of multiplication followed by the top-degree trace on a
homogeneous residue basis is nonsingular. Any nonvanishing permutation
term of its determinant matches complementary shifts.
-/

noncomputable section
namespace CharTwo.Vertex.Free

open Regular Matrix
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
  {H : ℤ → R → Prop} {d N : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
  [Fintype σ] [Fintype B]

omit [Fintype B] in
theorem Presentation.zero_shift [Nontrivial R] (P : Presentation K H d w r g)
    (G : Grading (algebraMap K R) H) : ∃ b, w b = 0 := by
  by_contra! hn
  have hx : H 0 1 := by simpa only [map_one] using G.scalar 1
  apply one_ne_zero (α := R)
  apply P.basis.repr.injective
  ext ⟨b,a⟩
  have he := P.project_repr G 0 1 (b,a)
  have hne : (0 : ℤ) ≠ (weight d w ((b,a) : Key σ B) : ℤ) := by
    have := hn b
    simp only [weight]
    omega
  rw [G.fixed hx,ite_eq_right hne] at he
  rw [map_zero]
  exact he

theorem nonzero_permutation (M : Matrix B B K) (h : ∀ c, M *ᵥ c = 0 → c = 0) :
    ∃ τ : B ≃ B, ∀ j, M (τ j) j ≠ 0 := by
  classical
  have hd : M.det ≠ 0 := by
    intro he
    obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr he
    exact hv (h v he)
  rw [det_apply] at hd
  obtain ⟨τ,_,hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hp : ∏ j, M (τ j) j ≠ 0 := fun he => hτ (by rw [he,smul_zero])
  exact ⟨τ,fun j => Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ _)⟩

theorem complementary (G : Grading (algebraMap K R) H)
    (hg : ∀ b, H (w b) (g b)) (hi : Independent (algebraMap K R) r g)
    (hs : ∀ x, ∃ c : B → K, x - (∑ b, algebraMap K R (c b) * g b) ∈ generated r Finset.univ)
    (hp : PairingAt K r H N) : ∃ τ : B ≃ B, ∀ j, w j + w (τ j) = N := by
  obtain ⟨f,hf,hd,hnd⟩ := hp
  let M : Matrix B B K := Matrix.of fun i j => f (g j*g i)
  have hM (c : B → K) (hc : M *ᵥ c = 0) : c = 0 := by
    let x := ∑ b, algebraMap K R (c b) * g b
    have hz (i) : f (x*g i) = 0 := by
      have he : ∑ j, f (g j*g i) * c j = 0 := congrFun hc i
      unfold x
      rw [Finset.sum_mul,map_sum,← he]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mul_assoc,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    have hm : x ∈ generated r Finset.univ := by
      apply hnd
      intro y
      obtain ⟨a,ha⟩ := hs y
      have he := hf _ (Ideal.mul_mem_left _ x ha)
      rw [mul_sub,map_sub,sub_eq_zero] at he
      rw [he,Finset.mul_sum,map_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [mul_left_comm x,← Algebra.smul_def,map_smul,hz,smul_zero]
    exact funext (hi c hm)
  obtain ⟨τ,ht⟩ := nonzero_permutation M hM
  refine ⟨τ,fun j => ?_⟩
  by_contra hn
  exact ht j (hd _ _ (by omega) (G.multiply (hg j) (hg (τ j))))

variable [DecidableEq σ]

theorem presentation_of_pairing_at [Nontrivial R] (G : Grading (algebraMap K R) H)
    (hd : 0 < d) (hr : ∀ i, H d (r i)) [Module.Finite K (R ⧸ generated r Finset.univ)]
    (h : Chain r ∅) (hp : PairingAt K r H N) (hn : N ≤ (d-1)*Fintype.card σ) :
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      Presentation K H d w r g ∧ ∃ (b : B) (τ : B ≃ B), w b = N ∧ ∀ j, w j + w (τ j) = w b := by
  obtain ⟨B,hB,g,w,hw,hg,hi,hs⟩ := bounded_residue G (G.top_of_pairing_at hp)
  have P : Presentation K H d w r g := by
    refine ⟨hd,?_,hr,hg,independent_of_regular h hi,span_of_residue G hd hr hg hs⟩
    intro b
    have he : (((d-1 : ℕ) : ℤ)) = d-1 := by omega
    rw [← he]
    exact_mod_cast (hw b).trans hn
  obtain ⟨τ,ht⟩ := complementary G hg hi hs hp
  obtain ⟨i,hi⟩ := P.zero_shift G
  have he : w (τ i) = N := by have := ht i;omega
  refine ⟨B,hB,w,g,P,τ i,τ,he,fun j => ?_⟩
  rw [ht j]
  omega

theorem presentation_of_pairing_le [Nontrivial R] (G : Grading (algebraMap K R) H)
    (hd : 0 < d) (hr : ∀ i, H d (r i)) [Module.Finite K (R ⧸ generated r Finset.univ)]
    (h : Chain r ∅) (hp : PairingAt K r H N) (hn : N ≤ (d-1)*Fintype.card σ) :
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      Presentation K H d w r g ∧ Symmetric w := by
  obtain ⟨B,hB,w,g,P,b,τ,_,ht⟩ := presentation_of_pairing_at G hd hr h hp hn
  exact ⟨B,hB,w,g,P,b,τ,ht⟩

theorem presentation_of_pairing [Nontrivial R] (G : Grading (algebraMap K R) H)
    (hd : 0 < d) (hr : ∀ i, H d (r i)) [Module.Finite K (R ⧸ generated r Finset.univ)]
    (h : Chain r ∅) (hp : PairingAt K r H ((d-1)*Fintype.card σ)) :
    ∃ (B : Type) (_ : Fintype B) (w : B → ℕ) (g : B → R),
      Presentation K H d w r g ∧ Symmetric w :=
  presentation_of_pairing_le G hd hr h hp le_rfl

/-- The ordinary multiplication pairing criterion on the parameter
quotients of C. -/
def RegularPairing (K : Type) [Field K] [Algebra K R] (H : ℤ → R → Prop) : Prop :=
  ∀ (d : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] (r : σ → R),
    System K H d r → Chain r ∅ ∧ PairingAt K r H ((d-1)*Fintype.card σ)

/-- Both the shift bound and shift symmetry follow from this one condition. -/
theorem exact_presentation [IsAlgClosed K] [Nontrivial R] [Algebra.FiniteType K R]
    (G : Grading (algebraMap K R) H) (hc : Connected K H) (hs : RegularPairing K H) :
    ∃ (d : ℕ) (σ B : Type) (_ : Fintype σ) (_ : Fintype B)
      (w : B → ℕ) (r : σ → R) (g : B → R), Presentation K H d w r g ∧
        ∃ (b : B) (τ : B ≃ B), w b = (d-1)*Fintype.card σ ∧ ∀ j, w j + w (τ j) = w b := by
  classical
  obtain ⟨d,σ,hσ,r,hp⟩ := system_exists G hc
  obtain ⟨hr,hb⟩ := hs d σ r hp
  let := hp.finite_residue
  obtain ⟨B,hB,w,g,P,hw⟩ := presentation_of_pairing_at G hp.pos hp.degree hr hb le_rfl
  exact ⟨d,σ,B,hσ,hB,w,r,g,P,hw⟩

/-- Both the shift bound and shift symmetry follow from this one condition. -/
theorem symmetric_presentation [IsAlgClosed K] [Nontrivial R] [Algebra.FiniteType K R]
    (G : Grading (algebraMap K R) H) (hc : Connected K H) (hs : RegularPairing K H) :
    ∃ (d : ℕ) (σ B : Type) (_ : Fintype σ) (_ : Fintype B)
      (w : B → ℕ) (r : σ → R) (g : B → R), Presentation K H d w r g ∧ Symmetric w := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,P,b,τ,_,ht⟩ := exact_presentation G hc hs
  exact ⟨d,σ,B,hσ,hB,w,r,g,P,b,τ,ht⟩

end CharTwo.Vertex.Free
