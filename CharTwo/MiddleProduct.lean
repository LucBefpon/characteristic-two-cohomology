import CharTwo.MiddleBasic

/-! # Multiplication and squares in the middle torus coordinate -/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


theorem left_mul {i j : F.P} (hx : x ∈ d.weights.eig G.regularL i)
    (hy : y ∈ d.weights.eig G.regularL j) : x*y ∈ d.weights.eig G.regularL (i+j) := by
  rintro _ ⟨t,rfl⟩
  have he : G.regularL (F.T.τ t) (x*y) = G.regularL (F.T.τ t) x * G.regularL (F.T.τ t) y :=
    map_mul (Arc.leftPull _) _ _
  have hf (b : F.P) : d.weights.χ b (F.T.τ t) = (character b t : K) := F.T.χ_apply _ _
  rw [he,(d.weights.mem_eig _).mp hx _ ⟨t,rfl⟩,(d.weights.mem_eig _).mp hy _ ⟨t,rfl⟩,
    hf,hf,hf,character_add,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem eval_proj (a i j : F.P) (x y : A) (g : G.Point K) :
    g.eval (d.regular_split.proj a (d.regular_split.proj i x * d.regular_split.proj j y)) =
      if a = i+j then g.eval (d.regular_split.proj i x) * g.eval (d.regular_split.proj j y)
      else 0 := by
  have h := left_mul (d.regular_split.weight_proj i x) (d.regular_split.weight_proj j y)
  split
  · next ha => rw [ha,d.regular_split.proj_same h,map_mul]
  · next ha => rw [d.regular_split.proj_other ha h,map_zero]

theorem middle_outside (h : a ∉ d.regular_split.support (G.regularL u x)) (v : G.Point K) :
    q.middle a x u v = 0 := by
  have hz : d.regular_split.proj a (G.regularL u x) = 0 := d.regular_split.zero_outside h
  rw [middle,hz,map_zero]
  rfl

theorem middle_mul (c : F.P) (x y : A) (u v : G.Point K) :
    q.middle c (x*y) u v =
      ∑ a ∈ d.regular_split.support (G.regularL u x),
        ∑ b ∈ d.regular_split.support (G.regularL u y),
          if c = a+b then q.middle a x u v * q.middle b y u v else 0 := by
  have he : G.regularL u (x*y) = G.regularL u x * G.regularL u y := map_mul (Arc.leftPull u) x y
  rw [middle,he,G.regular_apply]
  conv_lhs => rw [← d.regular_split.sum_proj (G.regularL u x),
    ← d.regular_split.sum_proj (G.regularL u y)]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,eval_proj,middle,G.regular_apply]
  exact Finset.sum_comm

theorem middle_mul_of (e : c = a+b)
    (h : ∀ i j, c = i+j → i ≠ a ∨ j ≠ b → q.middle i x u v * q.middle j y u v = 0) :
    q.middle c (x*y) u v = q.middle a x u v * q.middle b y u v := by
  rw [middle_mul,Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [ite_eq_left e]
    · intro j _ hj
      split
      · next he => exact h a j he (.inr hj)
      rfl
    intro hb
    rw [ite_eq_left e,q.middle_outside hb,mul_zero]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    split
    · next he => exact h i j he (.inl hi)
    rfl
  intro ha
  apply Finset.sum_eq_zero
  intro j _
  rw [q.middle_outside ha,zero_mul,ite_self]

theorem middle_mul_zero
    (h : ∀ i j, c = i+j → q.middle i x u v * q.middle j y u v = 0) :
    q.middle c (x*y) u v = 0 := by
  rw [middle_mul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split
  · next he => exact h i j he
  rfl

theorem middle_square [CharP K 2] (a : F.P) (x : A) (u v : G.Point K) :
    q.middle (a+a) (x^2) u v = q.middle a x u v ^ 2 := by
  let : Nontrivial A := G.ε.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K A) 2 (by decide)
  have he : G.regularL u (x^2) = G.regularL u x ^ 2 := map_pow (Arc.leftPull u) x 2
  rw [middle,he,G.regular_apply]
  conv_lhs => rw [← d.regular_split.sum_proj (G.regularL u x),← frobenius_def]
  simp only [map_sum,frobenius_def,sq,eval_proj]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
    rfl
  · intro j _ hj
    exact ite_eq_right (fun hh => hj (by
      funext k
      have := congrFun hh k
      simp only [Pi.add_apply] at this
      omega))
  intro ha
  rw [ite_eq_left rfl]
  change q.middle a x u v * q.middle a x u v = 0
  rw [q.middle_outside ha,zero_mul]

end
end CharTwo.AffineGroup.Flag.Data.SectionData
