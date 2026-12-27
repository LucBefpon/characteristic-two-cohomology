import PhaseTwo.SpanReduce

/-! # Fourth powers in the coordinate algebra of the orbit -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


omit [IsAlgClosed K] in
theorem fourth_add (x y : K) : (x+y)^4 = x^4+y^4 := by
  have he (x y : K) : (x+y)^2 = x^2+y^2 := by
    rw [_root_.add_sq,show (2 : K) = 0 from by simp,zero_mul,zero_mul,add_zero]
  rw [show 4 = (2 : ℕ)*2 from rfl,pow_mul,pow_mul,pow_mul,he,he]

def fourthSpace (n : G.Point K) : Submodule K (Tests G → K) where
  carrier := {z | ∃ b : A, z = (ρ n b)^4}
  zero_mem' := ⟨0,by rw [map_zero,zero_pow (by decide : 4 ≠ 0)]⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a+b,?_⟩
    rw [map_add]
    funext y
    rw [Pi.add_apply,Pi.pow_apply,Pi.pow_apply,Pi.pow_apply,Pi.add_apply,fourth_add]
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 4)
    refine ⟨b • a,?_⟩
    rw [map_smul,smul_pow,hb]

def FourthProjection (n : G.Point K) (q : A → A) : Prop :=
  ∀ (S : Finset (A × A)) (u : A × A → A) (c : A × A → K) (r : A),
    (∀ y, (ρ n r y)^4 = ∑ i ∈ S, ρ n (u i) y * c i) →
    ∀ y, ∑ i ∈ S, ρ n (u i) y * c i = ∑ i ∈ S, (ρ n (q (u i)) y)^4 * c i

omit [Algebra.FiniteType K A] in
theorem fourth_projection (n : G.Point K) : ∃ q, FourthProjection n q := by
  let V := fourthSpace n
  obtain ⟨W,hW⟩ := V.exists_isCompl
  let P := V.projection W hW
  have hp (a : A) : ∃ b, P (ρ n a) = (ρ n b)^4 := Submodule.projection_apply_mem hW _
  choose q hq using hp
  refine ⟨q,fun S u c r h y => ?_⟩
  have he : (ρ n r)^4 = ∑ i ∈ S, c i • ρ n (u i) := by
    funext z
    rw [Pi.pow_apply,h,Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  have hh : P ((ρ n r)^4) = (ρ n r)^4 :=
    Submodule.projection_apply_of_mem_left hW (show (ρ n r)^4 ∈ V from ⟨r,rfl⟩)
  rw [he,map_sum] at hh
  simp only [map_smul,hq] at hh
  have hv := congrFun hh.symm y
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,mul_comm] using hv

omit [IsAlgClosed K] in
theorem fourth_sum {I : Type} (S : Finset I) (u : I → K) :
    (∑ i ∈ S, u i)^4 = ∑ i ∈ S, u i^4 := by
  rw [show 4 = (2 : ℕ)*2 from rfl,pow_mul,CharTwo.sum_sq,CharTwo.sum_sq]
  exact Finset.sum_congr rfl fun _ _ => (pow_mul _ _ _).symm

end
end PhaseTwo.Span
