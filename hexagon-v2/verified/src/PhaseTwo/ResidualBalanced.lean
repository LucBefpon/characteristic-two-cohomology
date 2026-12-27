import PhaseTwo.ResidualAnti

/-!
# The commutator with the lift lies in the inverted torus

The assertion is a subgroup condition in the connected centralizer.
We check the torus and each root direction using the scaled path
uniqueness for fixed roots.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

open _root_.PhaseTwo.Rep
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

variable [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n : G.Point K} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem swap (S : G.Torus r) {x z : G.Point K}
    (hx : x ∈ S.central ⊤) (hz : z ∈ S.τ.range) : z * x = x * z :=
  Subgroup.mem_centralizer_iff.mp (S.central_commutes _ hx) z hz

def balanced (S : G.Torus r) (φ : G.Hom G) : Subgroup (G.Point K) where
  carrier := {m | m ∈ S.central ⊤ ∧ (φ.point m)⁻¹*m ∈ S.τ.range}
  one_mem' := ⟨Subgroup.one_mem _,by rw [map_one,inv_one,one_mul]; exact Subgroup.one_mem _⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨Subgroup.mul_mem _ hx hy,?_⟩
    rw [map_mul,mul_inv_rev,show ∀ a b c d : G.Point K, a*b*(c*d) = a*((b*c)*d) by
      intros; group,swap S hy hx',← mul_assoc]
    exact Subgroup.mul_mem _ hy' hx'
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨Subgroup.inv_mem _ hx,?_⟩
    have h := S.τ.range.inv_mem hx'
    have e := swap S hx h
    rw [mul_inv_rev,inv_inv] at h e
    rw [map_inv,inv_inv,show φ.point x * x⁻¹ = x⁻¹ * φ.point x by
      have e' := congrArg (· * x⁻¹) e
      simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using e'.symm]
    exact h

namespace Anti
variable {hs : Function.Surjective π}

theorem commutator (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1) (h : Anti F w n hs) :
    (subtorus F.T hs).central ⊤ ≤ balanced (subtorus F.T hs) (conjugate n) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hr : p.RootSpaces := rank.spaces hd
  let S := subtorus F.T hs
  have ht := torus_subcentral F.T hs
  apply F.T.generate (H := balanced S (conjugate n)) (S.central_connected ⊤)
    (le_inf ht (fun x hx => ⟨ht hx,by rw [conjugate_at]; exact h.difference x hx⟩)) rank.central
  intro i hne v hv hv' hw
  have hz := subcentral_weight F.T hs hv hw hv'
  have hi' : i ∈ d.signedRoots := (d.signed_roots red i).mpr ⟨hne,v,hv',hw⟩
  have hf : i ∈ fixedRoots d w := Finset.mem_filter.mpr ⟨hi',(h.kernel _).mp hz⟩
  have aux {a} (ha : a ∈ fixedRoots d w) (q : F.Parameter a) (t : K) :
      q.u t ∈ S.central ⊤ ⊓ balanced S (conjugate n) := by
    have hm := line_subcentral hs ((h.kernel _).mpr (Finset.mem_filter.mp ha).2) q t
    refine ⟨hm,hm,?_⟩
    have he := fixed_parameter_commutes hr hd hn hi ha q t
    have hn' := inv_eq_of_mul_eq_one_right (show n*n = 1 by rw [← sq,hi])
    rw [hn'] at he
    rw [conjugate_at,hn',he,inv_mul_cancel]
    exact Subgroup.one_mem _
  rcases (d.mem_signedRoots i).mp hi' with ha|ha
  · obtain ⟨c,rfl⟩ := hr.plus i ha v hw
    exact (p.root i ha).plus.velocity (aux hf _) c
  have hw' : F.T.Weight (- -i) v := by rwa [neg_neg]
  have hf' : - -i ∈ fixedRoots d w := by rwa [neg_neg]
  obtain ⟨c,rfl⟩ := hr.minus _ ha v hw'
  exact (p.root (-i) ha).minus.velocity (aux hf' _) c

end Anti

end
end PhaseTwo.Residual
