import CharTwo.StrongPolynomialGrading

/-!
# A symmetric polynomial presentation after adjoining a variable

Keep the common parameter degree d by adjoining the d-th power of the
new variable to the parameters. Its remaining powers yield d copies of
the old generators and complementary weights via i ↦ d−1−i.
-/
namespace CharTwo.Vertex.Adjoin
noncomputable section
open Polynomial Regular Free
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {H : ℤ → R → Prop} (G : Grading (algebraMap K R) H)


section Basis

variable {ι : Type*} (b : Module.Basis ι K R)

def monomialBasis : Module.Basis (ℕ × ι) K (Polynomial R) :=
  Module.Basis.ofRepr ((AddMonoidAlgebra.coeffLinearEquiv K).trans
    ((Finsupp.lcongr (Equiv.refl ℕ) b.repr).trans (Finsupp.curryLinearEquiv K).symm))

theorem monomialBasis_eq (n : ℕ) (i : ι) :
    monomialBasis b (n,i) = C (b i) * X^n := by
  rw [Module.Basis.apply_eq_iff,C_mul_X_pow_eq_monomial]
  apply (Finsupp.curryLinearEquiv K).injective
  change (Finsupp.curryLinearEquiv K) ((Finsupp.curryLinearEquiv K).symm
    ((Finsupp.lcongr (Equiv.refl ℕ) b.repr) (((monomial n) (b i)).coeff))) =
    (Finsupp.single (n,i) (1 : K)).curry
  rw [LinearEquiv.apply_symm_apply,coeff_monomial,Finsupp.lcongr_single,
    Finsupp.curry_single,b.repr_self]
  rfl

end Basis

variable {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}

def parameter (d : ℕ) (r : σ → R) : Option σ → Polynomial R
  | none => X^d
  | some i => C (r i)

def generators (d : ℕ) (g : B → R) (i : B × Fin d) : Polynomial R :=
  C (g i.1) * X ^ i.2.val

def shifts (d : ℕ) (w : B → ℕ) (i : B × Fin d) : ℕ := w i.1 + i.2.val

theorem shifts_symm (hd : 0 < d) (hw : Symmetric w) : Symmetric (shifts d w) := by
  obtain ⟨b,τ,hτ⟩ := hw
  refine ⟨(b,⟨d-1,by omega⟩),Equiv.prodCongr τ Fin.revPerm,?_⟩
  rintro ⟨j,a⟩
  change w j + a.val + (w (τ j) + a.rev.val) = w b + (d-1)
  rw [Fin.val_rev]
  have := hτ j
  omega

def index (d : ℕ) [NeZero d] :
    Key (Option σ) (B × Fin d) ≃ ℕ × Key σ B where
  toFun k := ((Nat.divModEquiv d).symm (k.2 none,k.1.2), k.1.1,k.2.some)
  invFun l := ((l.2.1,(Nat.divModEquiv d l.1).2),
    Finsupp.optionEquiv.symm ((Nat.divModEquiv d l.1).1,l.2.2))
  left_inv := by
    rintro ⟨⟨i,j⟩,a⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact congrArg ((i,j),·) (Finsupp.optionEquiv.symm_apply_apply a)
  right_inv := by
    rintro ⟨k,j,a⟩
    dsimp only
    have h := Finsupp.optionEquiv.apply_symm_apply ((Nat.divModEquiv d k).1,a)
    rw [Finsupp.optionEquiv_apply] at h
    rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
    exact congrArg (fun n => (n,j,a)) ((Nat.divModEquiv d).symm_apply_apply k)

theorem word_eq [NeZero d] (k : Key (Option σ) (B × Fin d)) :
    word (parameter d r) (generators d g) k =
      C (word r g (index d k).2) * X ^ (index d k).1 := by
  rcases k with ⟨⟨b,j⟩,a⟩
  change (a.prod fun i n => parameter d r i ^ n) * (C (g b) * X ^ j.val) =
    C (word r g (b,a.some)) * X ^ ((Nat.divModEquiv d).symm (a none,j))
  rw [Finsupp.prod_option_index a _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Nat.divModEquiv_symm_apply,word,map_mul]
  simp only [parameter,Finsupp.prod,map_prod,map_pow,pow_add,← pow_mul]
  rw [mul_comm d (a none)]
  ac_rfl

variable [Fintype σ]

theorem words (P : Presentation K H d w r g) [NeZero d] :
    (word (parameter d r) (generators d g)) =
      ⇑((monomialBasis P.basis).reindex (index d).symm) := by
  funext k
  rw [Module.Basis.reindex_apply,Equiv.symm_symm,word_eq]
  exact (congrArg (fun x => C x * X^(index d k).1) (P.basis_eq (index d k).2).symm).trans
    (monomialBasis_eq _ _ _).symm

include G in
theorem presentation (P : Presentation K H d w r g) :
    Presentation K (piece H) d (shifts d w) (parameter d r) (generators d g) := by
  let : NeZero d := ⟨P.pos.ne'⟩
  refine ⟨P.pos,?_,?_,?_,?_,?_⟩
  · rintro ⟨b,i⟩
    have := P.bound b
    rw [shifts,Fintype.card_option,Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    dsimp only
    omega
  · rintro (_|i)
    · exact x_power G d
    · exact constants G (P.parameter i)
  · rintro ⟨b,i⟩
    rw [shifts,Nat.cast_add]
    exact product G (constants G (P.generator b)) (x_power G i.val)
  · rw [words P]
    exact Module.Basis.linearIndependent _
  · rw [words P]
    exact Module.Basis.span_eq _

end
end CharTwo.Vertex.Adjoin
