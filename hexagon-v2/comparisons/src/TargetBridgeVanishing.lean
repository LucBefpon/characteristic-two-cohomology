import TargetBridgeSpec

/-! Uniform clearing of a denominator on compact opens. In particular
this works for arbitrary test rings, even if they have nilpotents. -/
namespace TargetBridge.Fractions
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {R : Type} [CommRing R]

theorem power_zero (d a : R) (h : ∀ q : PrimeSpectrum R, q ∈ basicOpen d →
    algebraMap R (Localization.AtPrime q.asIdeal) a = 0) : ∃ n : ℕ, d^n * a = 0 := by
  let I : Ideal R := {
    carrier := {r | r * a = 0}
    zero_mem' := zero_mul a
    add_mem' := fun {r s} hr hs => show (r+s)*a = 0 from by rw [add_mul, hr, hs, zero_add]
    smul_mem' := fun r s hs => show r*s*a = 0 from by rw [mul_assoc, hs, mul_zero] }
  suffices d ∈ I.radical from this
  rw [←vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal]
  intro q hq
  by_contra hn
  obtain ⟨b,he⟩ := (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl _ a).mp (h q hn)
  exact b.property ((mem_zeroLocus _ _).mp hq (show b.val ∈ I from he))

variable {K : Type} [Field K] [Algebra K R] {W : Opens (PrimeSpectrum R)}
    (s : Sec (fun p => p) K W) (c : R)

theorem represent_basic (x : W) :
    ∃ (d : R) (_ : x.val ∈ basicOpen d) (i : basicOpen d ≤ W) (a b : R),
      ∀ q : basicOpen d, b ∉ q.val.asIdeal ∧
        s.val (Opens.inclusion i q) * inc (fun p => p) q.val b = inc (fun p => p) q.val a := by
  obtain ⟨V,m,j,a,b,e⟩ := s.property x
  obtain ⟨_,⟨d,rfl⟩,hd,h⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open m V.isOpen
  exact ⟨d,hd,fun _ hp => j (h hp),a,b,fun q => e ⟨q.val,h q.property⟩⟩

theorem point_power (h : ∀ q : W, q.val ∈ basicOpen c → s.val q = 0) (x : W) :
    ∃ n : ℕ, s.val x * inc (fun p => p) x.val (c ^ n) = 0 := by
  obtain ⟨d,m,i,a,b,e⟩ := represent_basic s x
  have hv (q : PrimeSpectrum R) (hq : q ∈ basicOpen (d*c)) :
      algebraMap R (Localization.AtPrime q.asIdeal) a = 0 := by
    have hd := basicOpen_mul_le_left d c hq
    have hc := basicOpen_mul_le_right d c hq
    exact (e ⟨q,hd⟩).2.symm.trans
      ((congrArg (· * inc (fun p => p) q b) (h ⟨q,i hd⟩ hc)).trans (zero_mul _))
  obtain ⟨n,hn⟩ := power_zero _ _ hv
  rw [mul_pow] at hn
  let u := inc (fun p => p) x.val
  have hd : IsUnit (u d) := IsLocalization.map_units _
    (⟨d,m⟩ : x.val.asIdeal.primeCompl)
  have hb : IsUnit (u b) := IsLocalization.map_units _
    (⟨b,(e ⟨x.val,m⟩).1⟩ : x.val.asIdeal.primeCompl)
  have ha : s.val x * u b = u a := (e ⟨x.val,m⟩).2
  have hz := congrArg u hn
  rw [map_mul, map_mul, map_pow u d, map_zero, mul_assoc] at hz
  have h0 := (hd.pow n).mul_left_cancel (hz.trans (mul_zero _).symm)
  refine ⟨n, hb.mul_right_cancel ?_⟩
  change s.val x * u (c ^ n) * u b = 0 * u b
  rw [mul_comm (s.val x), mul_assoc, ha, h0, zero_mul]

theorem uniform_power (hw : IsCompact (W : Set (PrimeSpectrum R)))
    (h : ∀ q : W, q.val ∈ basicOpen c → s.val q = 0) :
    ∃ n : ℕ, s * coord (fun p => p) K W (c^n) = 0 := by
  let V (n : ℕ) := {q : PrimeSpectrum R | ∃ m : q ∈ W, s.val ⟨q,m⟩ * inc (fun p => p) q (c^n) = 0}
  have ho (n : ℕ) : IsOpen (V n) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨m,e⟩
    obtain ⟨B,hb,i,he⟩ := zero_near (fun p => p) continuous_id K m (s * coord (fun p => p) K W (c^n)) e
    exact ⟨B,fun z hz => ⟨i hz,congrArg (value (fun p => p) K (U := B) (x := z) hz) he⟩,B.isOpen,hb⟩
  have hm : Monotone V := by
    intro n l hnl q hq
    obtain ⟨m,he⟩ := hq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnl
    refine ⟨m, ?_⟩
    rw [pow_add, map_mul, ←mul_assoc, he, zero_mul]
  have hc : (W : Set (PrimeSpectrum R)) ⊆ ⋃ n, V n := by
    intro q m
    obtain ⟨n,e⟩ := point_power s c h ⟨q,m⟩
    exact Set.mem_iUnion.mpr ⟨n,m,e⟩
  obtain ⟨n,hn⟩ := hw.elim_directed_cover V ho hc hm.directed_le
  exact ⟨n,Subtype.ext (funext fun x : W => (hn x.property).choose_spec)⟩

#print axioms power_zero
#print axioms uniform_power

end
end TargetBridge.Fractions
