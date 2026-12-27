import PhaseTwo.ManuscriptLateSpAssembly

/-! # Theorem 12.6, elementary transvections in every coordinate pair -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.AffineGroup
open Orthogonal
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {M : Model G n} {hn : 0 < n}

theorem Available.move {v : Space n K} (h : Available M v) (g : G.Point K) :
    Available M (M.op g v) := by
  intro t
  obtain ⟨u,hu⟩ := h t
  refine ⟨g*(u*g⁻¹),fun x => ?_⟩
  have he : M.op g (M.op g⁻¹ x) = x := by rw [← M.mul,mul_inv_cancel,M.one]
  have hp : polar (M.op g v) x = polar v (M.op g⁻¹ x) := by
    rw [← M.symplectic g v (M.op g⁻¹ x),he]
  rw [M.mul,M.mul,hu,trans,trans,map_add,map_smul,he,hp]

theorem Available.smul {v : Space n K} (h : Available M v) (a : K) :
    Available M (a • v) := by
  intro t
  obtain ⟨g,hg⟩ := h (a*a*t)
  refine ⟨g,fun x => ?_⟩
  rw [hg,trans,trans,polar_smul,smul_smul]
  congr 2
  ring

theorem Available.back {v : Space n K} (g : G.Point K) (h : Available M (M.op g v)) :
    Available M v := by
  have h' := h.move g⁻¹
  rwa [← M.mul,inv_mul_cancel,M.one] at h'

variable [CharP K 2]

theorem lower_vector {i j : Fin n} (hij : i ≠ j)
    (h : Acts M (exchange (f i) (f j) 1)) (h' : Acts M (exchange (f j) (f i) 1))
    (hv : Available M (vec K (f j))) : Available M (vec K (f i)) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨u,hu⟩ := h'
  have he : M.op g (vec K (f j)) = vec K (f j) + vec K (f i) := by
    rw [hg]
    simp [exchange,mate_f,e,f,vec]
  have h₁ : M.op u (vec K (f j)) = vec K (f j) := by
    rw [hu]
    simp [exchange,mate_f,e,f,vec,hij]
  have h₂ : M.op u (vec K (f i)) = vec K (f i) + vec K (f j) := by
    rw [hu]
    simp [exchange,mate_f,e,f,vec]
  have hh := (hv.move g).move u
  rwa [he,map_add,h₁,h₂,add_comm (vec K (f i)),← add_assoc,twice K,zero_add] at hh

omit [CharP K 2] in
theorem exchange_flip (i j : Fin n) (t : K) :
    exchange (f i) (f j) t = exchange (e j) (e i) t := by
  funext x
  rw [exchange,exchange,mate_f,mate_f,mate_e,mate_e,add_comm (_ • _)]

theorem coordinate_available (h : Elementary M hn) (a : Slot n) : Available M (vec K a) := by
  suffices ∀ i, Available M (vec K (f i)) ∧ Available M (vec K (e i)) by
    obtain ⟨i,_|_⟩ := a
    · exact (this i).2
    exact (this i).1
  refine down_all (P := fun i => Available M (vec K (f i)) ∧ Available M (vec K (e i)))
    hn ⟨h.lastF,h.lastE⟩ ?_
  intro i j hij hj
  have h₁ := h.forward i j hij 1
  have h₂ := h.reverse i j hij 1
  have hne : i ≠ j := by omega
  refine ⟨lower_vector hne h₁ h₂ hj.1,?_⟩
  obtain ⟨g,hg⟩ := h₂
  obtain ⟨u,hu⟩ := h₁
  rw [exchange_flip] at hg hu
  have he : M.op g (vec K (e j)) = vec K (e j) + vec K (e i) := by
    rw [hg]
    simp [exchange,mate_e,e,f,vec]
  have hv : M.op u (vec K (e j)) = vec K (e j) := by
    rw [hu]
    simp [exchange,mate_e,e,f,vec,hne]
  have hw : M.op u (vec K (e i)) = vec K (e i) + vec K (e j) := by
    rw [hu]
    simp [exchange,mate_e,e,f,vec]
  have hh := (hj.2.move g).move u
  rwa [he,map_add,hv,hw,add_comm (vec K (e i)),← add_assoc,twice K,zero_add] at hh
end
end PhaseTwo.ManuscriptLate.Sp
