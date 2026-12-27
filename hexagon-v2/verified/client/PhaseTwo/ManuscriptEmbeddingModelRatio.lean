import PhaseTwo.ManuscriptEmbeddingModelCancel
import PhaseTwo.ManuscriptEmbeddingIterate

/-!
# Descent of a normalization denominator through a compatible splitting
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {T : Subalgebra K E} {q : T →ₐ[K] S} {a : T}
    {D : E →+ E} {e : ℕ}

theorem clear_ratio (ha : a ≠ 0) (x y z : T) :
    ((a^(2^e-1) * (a*x^(2^e) - y^(2^e)*z) : T) : E) =
    (a : E)^(2^e) * ((x : E)^(2^e) - (y : E)^(2^e) * (z * (a : E)⁻¹)) := by
  have hne : (a : E) ≠ 0 := fun h => ha (Subtype.ext h)
  have hm : 2^e - 1 + 1 = (2:ℕ)^e := Nat.sub_add_cancel (Nat.two_pow_pos _)
  simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_sub]
  rw [mul_sub,mul_sub,←mul_assoc,←pow_succ,hm]
  congr 1
  conv_rhs =>
    lhs
    rw [←hm,pow_succ]
  rw [mul_assoc,mul_left_comm (a : E),mul_left_comm (a : E) (z : E),mul_inv_cancel₀ hne,
    mul_one]

theorem descend [IsDomain S] (hq : Function.Surjective q)
    (ha : q a ≠ 0) (hc : q a ∈ conductor S) (hd : FLinear e D) (h1 : D 1 = 1)
    (hp : ∀ y ∈ idealSet (RingHom.ker q), D y ∈ idealSet (RingHom.ker q))
    (hn : ∀ z ∈ T, D (z * (a : E)⁻¹) ∈ T) : IsIntegrallyClosed S := by
  apply normal_of_power hc e
  intro u v w hw
  obtain ⟨x,rfl⟩ := hq u
  obtain ⟨y,rfl⟩ := hq v
  obtain ⟨z,rfl⟩ := hq w
  let b : T := ⟨_,hn z z.property⟩
  have hz : a*x^(2^e) - y^(2^e)*z ∈ RingHom.ker q := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,map_pow,map_pow,hw,sub_self]
  have hh := (RingHom.ker q).mul_mem_left (a^(2^e-1)) hz
  have h := hp _ ⟨(a^(2^e-1) * (a*x^(2^e) - y^(2^e)*z) : T).property,hh⟩
  have ha' : a ≠ 0 := fun h0 => ha (by rw [h0,map_zero])
  have he : D ((a^(2^e-1) * (a*x^(2^e) - y^(2^e)*z) : T) : E) =
      ((a * (x - y*b) : T) : E) := by
    rw [clear_ratio ha',hd,map_sub,hd,←mul_one ((x : E)^(2^e)),hd,h1,mul_one]
    rfl
  rw [he] at h
  have h' : q (a * (x - y*b)) = 0 := h.choose_spec
  rw [map_mul,map_sub,map_mul] at h'
  exact ⟨q b,sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ha)⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
