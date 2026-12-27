import PhaseTwo.InvariantJetCompare
import PhaseTwo.RepJetAdic
import CharTwo.LocalSpectrum

/-!
# Adic continuity of the inverse on an inclusion containing squares

The inverse followed backwards by Frobenius is a ring homomorphism
which sends the target point ideal into the source point ideal.
Artin–Rees on the source Frobenius recovers the desired order.
-/
namespace PhaseTwo.InvariantJet
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B C S T D : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
    [CommRing S] [CommRing T] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K C]
    [Algebra K S] [Algebra K T] [Algebra K D]
    {i : B →ₐ[K] A} {j : S →ₐ[K] C} {f : A →ₐ[K] C} {h : B →ₐ[K] S}
    {x : C →ₐ[K] K} {y : S →ₐ[K] K}

variable [CharP K 2] [IsAlgClosed K]

theorem reflects_order [Algebra.FiniteType K B] [IsDomain B]
    (hi : Function.Injective i) (hs : Local.Squares i.toRingHom)
    (u : A →ₐ[K] K) (n : ℕ) :
    ∃ m : ℕ, ∀ b : B, i b ∈ (RingHom.ker u)^(m+1) →
      b ∈ (RingHom.ker (u.comp i))^n := by
  let := u.toRingHom.domain_nontrivial
  let : CharP A 2 := charP_of_injective_algebraMap (algebraMap K A).injective 2
  let : CharP B 2 := charP_of_injective_algebraMap (algebraMap K B).injective 2
  let e := AlgEquiv.ofInjective i hi
  let t := e.symm.toRingHom.comp ((frobenius A 2).codRestrict i.range (fun a => hs a))
  have ht (a : A) : i (t a) = a^2 := congrArg Subtype.val (e.apply_symm_apply _)
  have hl : (RingHom.ker u).map t ≤ RingHom.ker (u.comp i) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change u (i (t a)) = 0
    rw [ht,map_pow,RingHom.mem_ker.mp ha,zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨m,_,hm⟩ := adic_power K (RingHom.ker (u.comp i)) n 2
  refine ⟨m,fun b hb => hm b ?_⟩
  have hv : t (i b) = b^2 := hi (by rw [ht,map_pow])
  rw [← hv]
  have hk : ((RingHom.ker u)^(m+1)).map t ≤ (RingHom.ker (u.comp i))^(m+1) := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hl _
  exact hk (Ideal.mem_map_of_mem _ hb)

end
end PhaseTwo.InvariantJet

