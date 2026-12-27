import PhaseTwo.SpanGenerators

/-! # An orbit lies in every subgroup containing its supported simple generators -/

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


variable {red : G.Reductive} (P : Packet red d x)

theorem unsupported_commute (red : G.Reductive) (x : Null G) (hb : b ∈ d.roots)
    (h : ¬ Supported d (orbitSpan x.val) b) (ha : a = b ∨ a = -b) (q : F.Parameter a)
    (t : K) {m : G.Point K} (hm : IsConj (expPoint red x).val m) :
    q.u t * m * (q.u t)⁻¹ = m := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hm
  have ht : tr (tr x g) (q.u t) = tr x g := Subtype.ext
    (unsupported_fixed red (orbit_stable x.val) hb h ha q t
      (orbit_stable _ g (orbit_mem x.val)))
  rw [← expPoint_equivariant,← expPoint_equivariant]
  exact congrArg (fun y => (expPoint red y).val) ht

theorem Packet.containment {H : Subgroup (G.Point K)}
    (h : ContainsSupported P.p (orbitSpan x.val) H) (ht : F.T.τ.range ≤ H)
    {m : G.Point K} (hm : IsConj (expPoint red x).val m) : m ∈ H := by
  have he : P.n ∈ H := by
    change (P.C.attach.toList.map P.liftRoot).prod ∈ H
    apply H.list_prod_mem
    rintro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hp,hn⟩ := h.lines red (orbit_stable x.val) P.spaces (P.cascade.sub a.property)
      (P.active a.property)
    rw [Packet.liftRoot,Root.representative]
    exact H.mul_mem (H.mul_mem (hp _ _) (hn _ _)) (hp _ _)
  obtain ⟨g,hg⟩ := isConj_iff.mp (P.group.symm.trans hm)
  change g * P.n * g⁻¹ = m at hg
  rw [← hg]
  apply by_simple red P.p (fun g => g * P.n * g⁻¹ ∈ H) _ _ _ g
  · simpa only [one_mul,inv_one,mul_one] using he
  · intro t u hu
    have h' := ht (show F.T.τ t ∈ F.T.τ.range from ⟨_,rfl⟩)
    rw [show F.T.τ t * u * P.n * (F.T.τ t * u)⁻¹ =
      F.T.τ t * (u * P.n * u⁻¹) * (F.T.τ t)⁻¹ by group]
    exact H.mul_mem (H.mul_mem h' hu) (H.inv_mem h')
  intro i t u hu
  have hi := node_root i
  have step {a} (ha : a = i.val ∨ a = -i.val) (q : F.Parameter a)
      (hq : Supported d (orbitSpan x.val) i.val → q.u t ∈ H) :
      q.u t * u * P.n * (q.u t * u)⁻¹ ∈ H := by
    rw [show q.u t * u * P.n * (q.u t * u)⁻¹ =
      q.u t * (u * P.n * u⁻¹) * (q.u t)⁻¹ by group]
    by_cases hs : Supported d (orbitSpan x.val) i.val
    · exact H.mul_mem (H.mul_mem (hq hs) hu) (H.inv_mem (hq hs))
    rwa [unsupported_commute (m := u * P.n * u⁻¹) red x hi hs ha q t
      (P.group.trans (isConj_iff.mpr ⟨u,rfl⟩))]
  exact ⟨step (.inl rfl) _ (fun hs => (h _ hi i.property hs t).1),
    step (.inr rfl) _ (fun hs => (h _ hi i.property hs t).2)⟩

def Fourth (d : F.Data) (W : Submodule K G.lie) (lam : F.P) : Prop :=
  ∀ a ∈ d.roots, Supported d W a → 4 ∣ Lattice.pair lam (d.coroot a)

def OnOrbit (n m : G.Point K) : Prop := m = 1 ∨ IsConj n m

include P in
theorem Packet.fourth (he : Fourth d (orbitSpan x.val) lam) (hd : d.Dominant lam)
    {f : A} (hf : F.Minor lam f) {g : G.Point K} (hg : OnOrbit (expPoint red x).val g) :
    ∃ r : A, G.regularR g f * f^3 = r^4 := by
  let := red.domain
  let := red.normal
  have hn : 0 < (4 : ℕ) := by decide
  let H := Minor.preserving G hf.nonzero hn
  have hm : g ∈ H := by
    rcases hg with rfl|hg
    · exact H.one_mem
    apply P.containment _ _ hg
    · intro a ha hs hu t
      constructor
      · obtain ⟨z,hz⟩ := he _ ha hu
        have hpos := hd a ha
        have hr : Lattice.pair lam (d.coroot a) = (↑(z.toNat*4 : ℕ) : ℤ) := by omega
        exact factor_ratio (Minor.root_ratio red hd hf P.spaces ha hs (Or.inr hr) t)
      have hh : G.rightPull ((P.p.root a ha).minus.u t) f = f :=
        hf.lower _ ((P.p.root a ha).negative t)
      change Minor.Ratio 4 f (G.rightPull ((P.p.root a ha).minus.u t) f)
      rw [hh]
      exact Minor.Ratio.refl _ _
    rintro _ ⟨t,rfl⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (character (-lam) t : K) hn
    change Minor.Ratio 4 f (G.rightPull (F.T.τ t) f)
    exact ⟨algebraMap K A r,1,one_ne_zero,by
      rw [one_pow,one_mul,← map_pow,hr,← Algebra.smul_def]
      exact hf.torus t⟩
  exact Minor.Ratio.clear hn (show Minor.Ratio 4 f (G.rightPull g f) from hm)

end
end PhaseTwo.Span
