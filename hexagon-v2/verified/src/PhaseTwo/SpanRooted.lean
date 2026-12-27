import PhaseTwo.SpanReduce

/-! # Local square roots whose first derivatives vanish at the vertex -/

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


variable {n : G.Point K} {v : G.lie} {f g : A}

def Stationary (v : G.lie) (f : A) : Prop := G.ε f = 1 ∧ v.val.lin f = 0

def Rooted (n : G.Point K) (v : G.lie) (f : A) : Prop :=
  ∃ a b : A, Stationary v a ∧ Stationary v b ∧
    ∀ m, IsConj n m → m.eval f * (m.eval a)^2 = (m.eval b)^2

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Stationary.one (v : G.lie) : Stationary v 1 :=
  ⟨map_one _,((mem_lie _).mp v.property).one⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Stationary.mul (hf : Stationary v f) (hg : Stationary v g) : Stationary v (f*g) :=
  ⟨by rw [map_mul,hf.1,hg.1,one_mul],by rw [v.property f g,hf.2,hg.2,mul_zero,mul_zero,add_zero]⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Stationary.pow (hf : Stationary v f) (k : ℕ) : Stationary v (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Stationary.one _
  | succ k h => rw [pow_succ]; exact h.mul hf

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Rooted.one (n : G.Point K) (v : G.lie) : Rooted n v 1 :=
  ⟨1,1,Stationary.one _,Stationary.one _,fun _ _ => by rw [map_one,one_mul]⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Rooted.mul (hf : Rooted n v f) (hg : Rooted n v g) : Rooted n v (f*g) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  exact ⟨a*c,b*d,ha.mul hc,hb.mul hd,fun m hm => by
    rw [map_mul,map_mul,map_mul,mul_pow,mul_pow,mul_mul_mul_comm,h m hm,k m hm]⟩

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Rooted.jet (hf : Rooted n v f) (hv : v ∈ groupTangent n)
    {z : A} (hz : f = z^2) : v.val.lin z = 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  have he : v.val.lin (z*a - b) = 0 := by
    apply hv
    rintro _ ⟨g,rfl⟩
    have hh := h _ (isConj_iff.mpr ⟨g,rfl⟩)
    rw [hz,map_pow,← mul_pow] at hh
    rw [map_sub,map_mul]
    exact sub_eq_zero.mpr (frobenius_inj K 2 hh)
  rwa [map_sub,v.property _ _,ha.2,hb.2,ha.1,mul_zero,one_mul,zero_add,sub_zero] at he

def Recorded (d : F.Data) (n : G.Point K) (v : G.lie) (a : F.P) : Prop :=
  (∀ b ∈ d.roots, Even (Lattice.pair a (d.coroot b))) ∧ F.T.dChar a v = 0 ∧
    ∃ f, LogWeight d a f ∧ G.ε f = 1 ∧ Rooted n v f

omit [Algebra.FiniteType K A] in
theorem Recorded.add (hv : v ∈ subgroupLie F.T.τ.range)
    (ha : Recorded d n v a) (hb : Recorded d n v b) : Recorded d n v (a+b) := by
  obtain ⟨he,hc,f,hf,hf',hfr⟩ := ha
  obtain ⟨he',hc',g,hg,hg',hgr⟩ := hb
  exact ⟨fun i hi => by rw [add_pair]; exact (he i hi).add (he' i hi),
    by rw [F.T.dChar_add hv,hc,hc',add_zero],f*g,hf.mul hg,
    by rw [map_mul,hf',hg',one_mul],hfr.mul hgr⟩

end
end PhaseTwo.Span
