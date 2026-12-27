import CharTwo.SymbolPGLEven

/-!
# A normal form for the even algebra over coordinate squares

This uses the projection to monomials with both exponents even.
It gives a two-element basis without assuming perfection.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable (K : Type) [Field K] [CharP K 2]

abbrev PSq := squares K (P K)

theorem square_generators : PSq K = Algebra.adjoin K {U K ^ 2,V K ^ 2} := by
  let T := Algebra.adjoin K {U K ^ 2,V K ^ 2}
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨p,rfl⟩
    change p^2 ∈ T
    induction p using MvPolynomial.induction_on with
    | C c => rw [C_eq_algebraMap];exact T.pow_mem (T.algebraMap_mem _) _
    | add p q hp hq => rw [AffineGroup.add_sq K];exact T.add_mem hp hq
    | mul_X p i hp =>
      rw [mul_pow]
      apply T.mul_mem hp
      apply Algebra.subset_adjoin
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  · apply Algebra.adjoin_le
    rintro _ (rfl|h)
    · exact sq_mem K _
    · rw [Set.mem_singleton_iff.mp h];exact sq_mem K _

def embedSquares : PSq K →ₐ[K] E K := Subalgebra.inclusion (squares_lt K).le

theorem embedSquares_injective : Function.Injective (embedSquares K) :=
  Subalgebra.inclusion_injective (squares_lt K).le

def mixed : E K := ⟨U K * V K,UV K⟩

theorem embed_square (x : E K) : ∃ a : PSq K, embedSquares K a = x^2 :=
  ⟨⟨x.val^2,sq_mem K _⟩,Subtype.ext rfl⟩

omit [CharP K 2] in
theorem even_form {p : P K} (hp : p ∈ E K) :
    ∃ a b : P K, a ∈ PSq K ∧ b ∈ PSq K ∧ a + b * (U K * V K) = p := by
  let m := U K * V K
  let T := PSq K
  have hbase (r : P K) (hr : r ∈ T) :
      ∃ a b : P K, a ∈ T ∧ b ∈ T ∧ a + b * m = r :=
    ⟨r,0,hr,T.zero_mem,by rw [zero_mul,add_zero]⟩
  change p ∈ Algebra.adjoin K _ at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl|rfl|he
    · exact hbase _ (sq_mem K _)
    · exact ⟨0,1,T.zero_mem,T.one_mem,by rw [one_mul,zero_add]⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact hbase _ (sq_mem K _)
  | algebraMap c => exact hbase _ (T.algebraMap_mem c)
  | add x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    obtain ⟨c,d,hc,hd,rfl⟩ := hy
    exact ⟨a+c,b+d,T.add_mem ha hc,T.add_mem hb hd,by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    obtain ⟨c,d,hc,hd,rfl⟩ := hy
    exact ⟨a*c + b*d*m^2,a*d + b*c,
      T.add_mem (T.mul_mem ha hc) (T.mul_mem (T.mul_mem hb hd) (sq_mem K _)),
      T.add_mem (T.mul_mem ha hd) (T.mul_mem hb hc),by dsimp [m];ring⟩

theorem normal_form (x : E K) : ∃ a b : PSq K, embedSquares K a + embedSquares K b * mixed K = x := by
  obtain ⟨a,b,ha,hb,e⟩ := even_form K x.property
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,Subtype.ext e⟩

theorem even_part_linear (x : P K) (hx : x ∈ PSq K) (y : P K) :
    Squares.evenPart (x*y) = x * Squares.evenPart y := by
  change x ∈ Algebra.adjoin K _ at hx
  induction hx using Algebra.adjoin_induction generalizing y with
  | mem x hx => obtain ⟨x,rfl⟩ := hx;exact Squares.evenPart_project _ _
  | algebraMap c => rw [←Algebra.smul_def,map_smul,Algebra.smul_def]
  | add x z _ _ hx hz => rw [add_mul,map_add,hx,hz,add_mul]
  | mul x z _ _ hx hz => rw [mul_assoc,hx,hz,mul_assoc]

theorem independent (b a : PSq K) (h : embedSquares K b * mixed K = embedSquares K a) :
    b = 0 := by
  have e : b.val * (U K * V K) = a.val := congrArg Subtype.val h
  have he := even_part_linear K a.val a.property 1
  rw [mul_one,Squares.evenPart_one,mul_one] at he
  have h' := congrArg Squares.evenPart e
  rw [even_part_linear K _ b.property,he,←e] at h'
  by_contra hb
  have hb' : b.val ≠ 0 := fun h0 => hb (Subtype.ext h0)
  exact uv_not_squares K ((mul_left_cancel₀ hb' h') ▸ Squares.evenPart_mem _)

theorem unique_form (a b c d : PSq K)
    (e : embedSquares K a + embedSquares K b * mixed K =
      embedSquares K c + embedSquares K d * mixed K) : a = c ∧ b = d := by
  have h : b = d := by
    apply sub_eq_zero.mp
    apply independent K _ (c-a)
    rw [map_sub,sub_mul,map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (embedSquares K a),e])
  rw [h] at e
  exact ⟨embedSquares_injective K (add_right_cancel e),h⟩

end
end CharTwo.PGL2
