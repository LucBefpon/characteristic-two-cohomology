import PhaseTwo.EtaleNeighborhoodApprox
import PhaseTwo.MultiplicityLocalJets

/-! # Flatness from all rational jet isomorphisms -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Multiplicity
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] [Algebra R S] [IsScalarTower K R S]


/-- The degree-one encoding of a tensor in the kernel vanishes to arbitrary
order at every point, by approximating coefficients and applying Artin–Rees. -/
theorem kernel_order [IsNoetherianRing R] {I : Ideal R}
    (w : (S ⊗[R] reesAlgebra I) →ₐ[K] K)
    (h : JetAt (IsScalarTower.toAlgHom K R S)
      (w.comp (IsScalarTower.toAlgHom K S (S ⊗[R] reesAlgebra I))))
    {z : S ⊗[R] I} (hz : contract S I z = 0) (q : ℕ) :
    (encode I).lTensor S z ∈ (RingHom.ker w)^q := by
  let C := S ⊗[R] reesAlgebra I
  let v := w.comp (IsScalarTower.toAlgHom K S C)
  let f := IsScalarTower.toAlgHom K R S
  let p := RingHom.ker (v.comp f)
  let m := RingHom.ker v
  let n := RingHom.ker w
  have hj (a : ℕ) (s : S) (hs : s ∈ m^a) : algebraMap S C s ∈ n^a :=
    map_power (algebraMap S C) (fun _ h' => h') hs
  have hp (a : ℕ) (r : R) (hr : r ∈ p^a) :
      algebraMap S C (algebraMap R S r) ∈ n^a :=
    hj a _ ((h.power_iff a r).mpr hr)
  obtain ⟨k,hk⟩ := artin_rees_ideals p I
  obtain ⟨x,hx,hex⟩ := approximate_tensor (m := m^(q+k+1)) (J := n^(q+k+1))
    (h.approximate (q+k)) (hj _) z
  rw [hz,sub_zero] at hx
  have hxp : x.val ∈ p^(q+k+1) := (h.power_iff _ _).mp hx
  have hxi : x.val ∈ p^q * I := by
    have hh := hk (q+k) (show x.val ∈ p^(q+k) ⊓ I from
      ⟨Ideal.pow_le_pow_right (Nat.le_succ _) hxp,x.property⟩)
    rwa [Nat.add_sub_cancel] at hh
  have he := encode_mul (hp q) x hxi
  have hu := (n^q).sub_mem he (Ideal.pow_le_pow_right (by omega : q ≤ q+k+1) hex)
  rwa [sub_sub_cancel] at hu

/-- For finite type affine algebras over an algebraically closed field, unique
lifting at all closed points implies flatness, also for nonreduced algebras. -/
theorem jet_flat [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (h : ∀ v, JetAt (IsScalarTower.toAlgHom K R S) v) : Flat R S := by
  let := Algebra.FiniteType.isNoetherianRing K R
  apply ideal_flat
  intro I
  let C := S ⊗[R] reesAlgebra I
  let : Algebra.FiniteType K C := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K S) (Algebra.FiniteType.baseChange S)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hzero : contract S I z = 0 := by rw [contract,LinearMap.comp_apply,hz,map_zero]
  apply encode_injective S I
  rw [map_zero]
  exact zero_of_jets (K := K) (fun w => kernel_order w (h _) hzero)


end
end PhaseTwo.EtaleNeighborhood
