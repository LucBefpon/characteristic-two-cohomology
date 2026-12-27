import CharTwo.VertexHeightUnbounded
import CharTwo.VertexFRegular

/-!
# A splitting of the filtration linear over the lifted parameters
A homogeneous basis with arbitrarily large shifts may be lifted
word by word. The resulting linear equivalence and its inverse
intertwine the respective actions of the polynomial subalgebra.
-/
noncomputable section
namespace CharTwo.Vertex.Transfer.Height

open Free Regular MvPolynomial FRegular
set_option autoImplicit false

variable {I σ B K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]
  {J : Increasing K R} {H : ℤ → C → Prop} {E : Height K J H}
  {d : ℕ} {w : B → ℕ} {r : σ → C} {g : B → C} {s : σ → R} {u : B → R}


abbrev HeightChoice (E : Height K J H) :=
  Associated.Choice E.A (concentratedGrading K C) (concentratedGrading K R)

theorem choice_of_words {v : I → C} {y : I → R} {a : I → ℕ}
    (hv : ∀ i, E.A.Rep (a i) (v i) (y i)) (hi : LinearIndependent K v)
    (hs : Submodule.span K (Set.range v) = ⊤) :
    ∃ L : HeightChoice E, ∀ i, L.equiv (v i) = y i := by
  let b := Module.Basis.mk hi hs.ge
  let l := b.constr K y
  have hl (i : I) : l (v i) = y i := by
    rw [show v i = b i from (congrFun (Module.Basis.coe_mk hi hs.ge) i).symm]
    exact b.constr_basis K _ _
  refine ⟨⟨l,?_,?_⟩,hl⟩
  · intro q z
    change l ((if q = 0 then AddMonoidHom.id C else 0) z) =
      (if q = 0 then AddMonoidHom.id R else 0) _
    split
    · rfl
    exact map_zero _
  intro m z
  have hz : z ∈ Submodule.span K (Set.range v) := by rw [hs]; trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    have he := E.A.proj_orthogonal m (a i) (v i)
    rw [(hv i).fixed] at he
    rw [he]
    split
    · next h => rw [hl,h]; exact hv i
    rw [map_zero]
    exact E.A.zero _
  | zero => rw [map_zero,map_zero]; exact E.A.zero _
  | add _ _ _ _ hx hy => rw [map_add,map_add]; exact hx.add hy
  | smul c z _ hz => rw [map_smul,map_smul]; exact hz.smul c

namespace HeightChoice

variable (L : HeightChoice E)

theorem parameter (hl : ∀ k, L.equiv (word r g k) = word s u k)
    (hs : Submodule.span K (Set.range (word r g)) = ⊤) (i : σ) (x : C) :
    L.equiv (r i * x) = s i * L.equiv x := by
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨b,a⟩,rfl⟩ := hz
    rw [← word_succ,hl,hl,word_succ]
  | zero => rw [mul_zero,map_zero,mul_zero]
  | add _ _ _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy,mul_add]
  | smul c z _ hz => rw [mul_smul_comm,map_smul,hz,map_smul,mul_smul_comm]

theorem polynomial (hl : ∀ k, L.equiv (word r g k) = word s u k)
    (hs : Submodule.span K (Set.range (word r g)) = ⊤) (p : Poly σ K) (x : C) :
    L.equiv (aeval r p * x) = aeval s p * L.equiv x := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,aeval_C,← Algebra.smul_def,← Algebra.smul_def,map_smul]
  | add p q hp hq => rw [map_add,map_add,add_mul,map_add,hp,hq,add_mul]
  | mul_X p i hp =>
    rw [map_mul (aeval r),map_mul (aeval s),aeval_X,aeval_X,mul_comm _ (r i),mul_assoc,
      L.parameter hl hs,hp,mul_comm _ (s i),mul_assoc]

theorem inverse_polynomial (hl : ∀ k, L.equiv (word r g k) = word s u k)
    (hs : Submodule.span K (Set.range (word r g)) = ⊤) (p : Poly σ K) (x : R) :
    L.equiv.symm (aeval s p * x) = aeval r p * L.equiv.symm x := by
  apply L.equiv.injective
  rw [LinearEquiv.apply_symm_apply,L.polynomial hl hs,LinearEquiv.apply_symm_apply]

end HeightChoice

end CharTwo.Vertex.Transfer.Height
