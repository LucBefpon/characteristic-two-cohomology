import CharTwo.VertexMatrixLinear
import CharTwo.VertexSchemeNormal

/-!
# Unipotence on the whole group functor

A finite-dimensional matrix realization is given by a rational action
whose coefficients generate the coordinate algebra. We impose matrix
unipotence on all test algebras, even nonreduced ones. For a reduced
subgroup over the geometric field, the uniform power of two on ground
points holds at the universal point. This proves the matrix condition
in every rational representation with a common exponent.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B S M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B}

namespace Representation
variable [CharP K 2]

theorem test_double (a : Module.End S (S ⊗[K] M)) : a+a = 0 :=
  LinearMap.ext fun x => Vertex.twice (K := K) (a x)

theorem ring_diff_power {R : Type} [Ring R] (h : ∀ r : R, r + r = 0) (a : R) (n : ℕ) :
    (a-1)^(2^n : ℕ) = a^(2^n : ℕ)+1 := by
  have e : -(1 : R) = 1 := neg_eq_of_add_eq_zero_left (h _)
  rw [sub_eq_add_neg,e]
  induction n with
  | zero => rw [pow_zero,pow_one,pow_one]
  | succ n ih =>
    rw [pow_succ,pow_mul,ih,pow_mul,show ∀ a : R, (a+1)^2 = a^2+1 from ?_]
    intro b
    rw [pow_two,add_mul,mul_add,one_mul,mul_one,add_assoc,← add_assoc b,h,zero_add,pow_two]

theorem test_diff_power (a : Module.End S (S ⊗[K] M)) (n : ℕ) :
    (a-1)^(2^n : ℕ) = a^(2^n : ℕ)+1 :=
  ring_diff_power test_double a n

theorem test_nilpotent_of_pow (V : G.Representation M) (g : G.Point S) {n : ℕ}
    (hg : g^(2^n : ℕ) = 1) : (V.onTest S g-1)^(2^n : ℕ) = 0 := by
  rw [test_diff_power,←map_pow,hg,map_one,test_double]

theorem MatrixEmbedding.test_nilpotent_iff {V : G.Representation M} (h : V.MatrixEmbedding)
    (g : G.Point S) : IsNilpotent (V.onTest S g-1) ↔ ∃ n : ℕ, g^(2^n : ℕ) = 1 := by
  constructor
  · rintro ⟨n,hn⟩
    have he := pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le hn
    rw [test_diff_power,←map_pow] at he
    refine ⟨n,h.faithful ?_⟩
    rw [map_one]
    exact (show ∀ a : Module.End S (S ⊗[K] M), a+1 = 0 → a = 1 from by
      intro a ha
      calc
        _ = a+1+1 := by rw [add_assoc,test_double,add_zero]
        _ = 1 := by rw [ha,zero_add]) _ he
  rintro ⟨n,hn⟩
  exact ⟨2^n,V.test_nilpotent_of_pow g hn⟩

end Representation

namespace Hom
variable (f : D.Hom G)

/-- Matrix unipotence in a finite-dimensional closed realization over K.
The condition is tested over arbitrary commutative K-algebras. -/
def SchemeUnipotent : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K M) (V : G.Representation M),
    Module.Finite K M ∧ V.MatrixEmbedding ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : D.Point S),
        IsNilpotent (V.onTest S (f.point x) - 1)

variable [CharP K 2]

theorem SchemeUnipotent.ground {f : D.Hom G} (h : f.SchemeUnipotent) :
    G.Unipotent (f.point (R := K)).range := by
  obtain ⟨M,_,_,V,_,hv,hu⟩ := h
  rintro _ ⟨x,rfl⟩
  exact (hv.test_nilpotent_iff _).mp (hu K x)

variable [Algebra.FiniteType K A]

theorem unipotent_power (hd : D.separating) (h : G.Unipotent (f.point (R := K)).range) :
    ∃ n : ℕ, ∀ (S : Type) [CommRing S] [Algebra K S] (x : D.Point S),
      (f.point x)^(2^n : ℕ) = 1 := by
  obtain ⟨n,hn⟩ := Vertex.unipotent_exponent G
  have he : (f.point D.generic)^(2^n : ℕ) = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply hd
    intro g
    change (Point.extend g.eval ((f.point D.generic)^(2^n : ℕ))).eval a =
      (Point.extend g.eval (1 : G.Point B)).eval a
    rw [map_pow,map_one,f.point_extend,hn _ (h _ ⟨g,rfl⟩)]
  refine ⟨n,fun S _ _ x => ?_⟩
  have e := congrArg (Point.extend x.eval) he
  rwa [map_pow,map_one,f.point_extend] at e

theorem unipotent_all_matrices (hd : D.separating)
    (h : G.Unipotent (f.point (R := K)).range) :
    ∃ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Module K M] (V : G.Representation M)
      (S : Type) [CommRing S] [Algebra K S] (x : D.Point S),
        (V.onTest S (f.point x) - 1)^(2^n : ℕ) = 0 := by
  obtain ⟨n,hn⟩ := f.unipotent_power hd h
  exact ⟨n,fun _ _ _ V S _ _ x => V.test_nilpotent_of_pow _ (hn S x)⟩

theorem schemeUnipotent_iff (hg : G.separating) (hd : D.separating) :
    f.SchemeUnipotent ↔ G.Unipotent (f.point (R := K)).range := by
  refine ⟨SchemeUnipotent.ground,fun h => ?_⟩
  obtain ⟨W,hw,V,hv,_⟩ := finite_matrix_embedding hg
  obtain ⟨n,hn⟩ := f.unipotent_all_matrices hd h
  exact ⟨W,inferInstance,inferInstance,V,hw,hv,fun S _ _ x => ⟨2^n,hn W V S x⟩⟩

theorem schemeUnipotent_iff_matrix (hg : G.separating) (hd : D.separating) :
    f.SchemeUnipotent ↔ G.MatrixUnipotent (f.point (R := K)).range :=
  (f.schemeUnipotent_iff hg hd).trans (unipotent_iff_matrix _)

/-- The condition is intrinsic to the subgroup. One can realize it in
its own matrix group, without reference to the ambient embedding. -/
theorem ClosedImmersion.intrinsic_iff {f : D.Hom G} (hf : f.ClosedImmersion)
    (hg : G.separating) (hd : D.separating) :
    f.SchemeUnipotent ↔ (id D).SchemeUnipotent := by
  let := hf.finite_type
  rw [f.schemeUnipotent_iff hg hd,(id D).schemeUnipotent_iff hd hd]
  constructor
  · rintro h _ ⟨x,rfl⟩
    obtain ⟨n,hn⟩ := h _ ⟨x,rfl⟩
    change ∃ n : ℕ, x^(2^n : ℕ) = 1
    exact ⟨n,hf.injective (by rw [map_pow,hn,map_one])⟩
  rintro h _ ⟨x,rfl⟩
  obtain ⟨n,hn⟩ := h _ ⟨x,rfl⟩
  change x^(2^n : ℕ) = 1 at hn
  exact ⟨n,by rw [←map_pow,hn,map_one]⟩

end Hom
end
end CharTwo.AffineGroup
