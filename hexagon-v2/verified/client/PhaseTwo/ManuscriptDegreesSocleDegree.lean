import PhaseTwo.ManuscriptDegreesLifts
import CharTwo.VertexResidueTrace

/-! # The socle is exactly the indicated quotient piece -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

theorem socle_degree (hc : Connected K H) {N : ℕ} (hp : PairingAt K ℓ H N) (x : S) :
    Socle (generated ℓ Finset.univ) H x ↔
      Ideal.Quotient.mk (generated ℓ Finset.univ) x ∈ FreeBasis.quotPart L ℓ N := by
  let I := generated ℓ Finset.univ
  have hs {y : S} (hy : H N y) : Socle I H y :=
    fun hq hz => L.top_of_pairing_at hp (by omega) (L.multiply hy hz)
  constructor
  · intro hx
    obtain ⟨f,hf,hd,hn⟩ := hp
    have he : f x = f (L.proj N x) := by
      obtain ⟨U,hU⟩ := L.decompose x
      rw [←hU,map_sum,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = (N : ℤ)
      · rw [hi,L.fixed (L.homogeneous _ _)]
      rw [L.on_pure (L.homogeneous _ _),ite_eq_right (Ne.symm hi),map_zero]
      exact hd i _ hi (L.homogeneous _ _)
    refine ⟨L.proj N x,L.homogeneous _ _,?_⟩
    symm
    apply Ideal.Quotient.eq.mpr
    apply socle_zero L hc hf hn
    · intro q z hq hz
      rw [sub_mul]
      exact I.sub_mem (hx hq hz) (hs (L.homogeneous _ _) hq hz)
    rw [map_sub,he,sub_self]
  rintro ⟨y,hy,he⟩ q z hq hz
  have hm : y - x ∈ I := Ideal.Quotient.eq.mp he
  have hb := I.sub_mem (hs hy hq hz) (Ideal.mul_mem_right z I hm)
  rwa [sub_mul,sub_sub_cancel] at hb

end Generic

end
end PhaseTwo.ManuscriptDegrees
