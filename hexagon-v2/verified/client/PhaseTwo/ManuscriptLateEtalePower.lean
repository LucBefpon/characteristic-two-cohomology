import PhaseTwo.CoverCommutatorUniversal
import PhaseTwo.RepDTorsion
import PhaseTwo.DerivedCoverKernel

/-! # Theorem 12.6, square-one points along an étale central cover

The finite étale kernel is killed by an odd integer. That power of
any lift of an involution is independent of the chosen lift, so descends
from a faithfully flat test algebra. This argument includes nilpotent tests.
-/
namespace PhaseTwo.ManuscriptLate.EtalePower
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.Rep PhaseTwo.DerivedCover PhaseTwo.CoverCommutator
set_option autoImplicit false
set_option maxHeartbeats 840000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

def Kills (π : Y.Hom G) (n : ℕ) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (a : Y.Point S), π.point a = 1 → a ^ n = 1

theorem odd_kernel [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (red : Y.Reductive) (hπ : CentralIsogeny π) (he : Etale.Certificate π.pull) :
    ∃ m : ℕ, Odd m ∧ Kills π m := by
  obtain ⟨n,hn,hpow⟩ := kernel_exponent red hπ
  obtain ⟨k,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨F⟩ := flag_existence K Y red
  have hk (c : Y.Point K) (hc : π.point c = 1) : c ^ m = 1 := by
    have ht := center_le_torus red F.T F.maximal (hπ.central K c hc)
    apply F.T.no_unipotent (F.T.τ.range.pow_mem ht m)
    exact ⟨k,by rw [← pow_mul,Nat.mul_comm]; exact hpow K c hc⟩
  let z : Y.Point (isoKernel π) := ⟨kernelRestrict π⟩
  obtain ⟨I,_,⟨e⟩⟩ := (etale_iff_kernel hπ).mp he
  have hz : z^m = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    apply e.injective
    funext i
    let f := (Pi.evalAlgHom K (fun _ : I => K) i).comp e.toAlgHom
    change (Point.extend f (z^m)).eval b = (Point.extend f 1).eval b
    rw [map_pow,map_one,hk]
    rw [extend_point,show π.point z = 1 from generic_kernel π,map_one]
  refine ⟨m,ho,?_⟩
  intro S _ _ x hx
  obtain ⟨f,hf⟩ := kernel_lift hx
  have h : Point.extend f z = x := Point.ext hf
  have hh := congrArg (Point.extend f) hz
  rwa [map_pow,h,map_one] at hh

variable {n : ℕ}

theorem same_power (hπ : CentralIsogeny π) (h : Kills π n)
    {a b : Y.Point R} (he : π.point a = π.point b) : a^n = b^n := by
  have hc : π.point (a * b⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  have hm : Commute (a * b⁻¹) b :=
    (Subgroup.mem_center_iff.mp (hπ.central R _ hc) _).symm
  have hh := hm.mul_pow n
  rwa [inv_mul_cancel_right,h R _ hc,one_mul] at hh

theorem odd_power {P : Type} [Group P] (hn : Odd n) {x : P} (hx : x^2 = 1) : x^n = x := by
  obtain ⟨l,rfl⟩ := hn
  rw [pow_succ,pow_mul,hx,one_pow,one_mul]

theorem unique (hπ : CentralIsogeny π) (hn : Odd n) (h : Kills π n)
    {a b : Y.Point R} (ha : a^2 = 1) (hb : b^2 = 1) (he : π.point a = π.point b) : a = b := by
  have hh := same_power hπ h he
  rwa [odd_power hn ha,odd_power hn hb] at hh

theorem lift (hπ : CentralIsogeny π) (hn : Odd n) (h : Kills π n)
    (x : G.Point R) (hx : x^2 = 1) : ∃ y : Y.Point R, y^2 = 1 ∧ π.point y = x := by
  obtain ⟨S,_,_,i,a,hi,ha⟩ := one_lift hπ x
  have hc : Compatible i (a^n).eval := by
    intro T _ _ u v huv
    change (Point.extend u (a^n)).eval = (Point.extend v (a^n)).eval
    rw [map_pow,map_pow]
    apply congrArg Point.eval
    apply same_power hπ h
    rw [extend_point,extend_point,ha,extend_comp,extend_comp,huv]
  obtain ⟨y,hy⟩ := Rep.compatible_descent hi _ hc
  have hl : Point.extend i (⟨y⟩ : Y.Point R) = a^n := Point.ext hy
  refine ⟨⟨y⟩,extend_injective Y hi ?_,extend_injective G hi ?_⟩
  · rw [map_pow,map_one,hl,← pow_mul,Nat.mul_comm,pow_mul]
    exact h S _ (by rw [map_pow,ha,← map_pow,hx,map_one])
  rw [← extend_point,hl,map_pow,ha,← map_pow,odd_power hn hx]

end
end PhaseTwo.ManuscriptLate.EtalePower
