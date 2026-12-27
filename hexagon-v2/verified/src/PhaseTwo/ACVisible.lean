import PhaseTwo.ACAdDetect

/-! # Detecting the Weyl orbits of the matrix columns -/

namespace CharTwo.PhaseTwo.AC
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


variable {p : Generators G} {f : Vec A}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem eval_shiftR (g h : G.Point K) (f : A) : g.eval (G.regularR h f) = (g*h).eval f := by
  rw [← G.regular_apply,regular_right]
  rfl

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Generators.FieldColumn.right (h : p.FieldColumn f) (g : G.Point K) :
    p.FieldColumn (fun i => G.regularR g (f i)) := by
  have he (u : G.Point K) : evaluate u (fun i => G.regularR g (f i)) = evaluate (u*g) f :=
    funext fun i => eval_shiftR _ _ _
  intro l t x
  rw [he,he,mul_assoc,h]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Generators.FieldFixed.right {a : A} (h : p.FieldFixed a) (g : G.Point K) :
    p.FieldFixed (G.regularR g a) := by
  intro l t x
  rw [eval_shiftR,mul_assoc,h,eval_shiftR]

theorem orbit_induction (red : G.Reductive) (q : d.RootGroups) (P : (A →ₗ[K] K) → Prop)
    (ht : ∀ t ℓ, P ℓ → P (ℓ.comp (G.regularL (F.T.τ t))))
    (hr : ∀ (i : Node d) (x : K) ℓ, P ℓ →
      P (ℓ.comp (G.regularL ((rootAt q i).plus.u x))) ∧
      P (ℓ.comp (G.regularL ((rootAt q i).minus.u x))))
    {ℓ : A →ₗ[K] K} (he : P ℓ) (g : G.Point K) : P (ℓ.comp (G.regularL g⁻¹)) := by
  have hmul (a b : Module.End K A) : ℓ.comp (a*b) = (ℓ.comp a).comp b := by ext; rfl
  apply by_simple red q (fun u => P (ℓ.comp (G.regularL u⁻¹)))
  · rw [inv_one,map_one,show ℓ.comp (1 : Module.End K A) = ℓ by ext; rfl]
    exact he
  · intro t u hu
    rw [mul_inv_rev,← map_inv,map_mul,hmul]
    exact ht t⁻¹ (ℓ.comp (G.regularL u⁻¹)) hu
  intro i x u hu
  rw [mul_inv_rev,mul_inv_rev,Parameter.involution,Parameter.involution,map_mul,map_mul,hmul,hmul]
  exact hr i x (ℓ.comp (G.regularL u⁻¹)) hu

def ColumnOrbit (G : AffineGroup K A) (f : Vec A) : Prop :=
  ∀ (ℓ : A →ₗ[K] K), (∀ i, ℓ (f i) = 0) → ∀ g : G.Point K, ℓ (G.regularL g⁻¹ (f 7)) = 0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem ColumnOrbit.visible (h : ColumnOrbit G f) (sep : G.separating)
    (hf : p.FieldColumn f) : Visible p (f 7) := by
  intro v hv g u
  rw [shift,G.commutesLR]
  exact h (v.val.lin.comp (G.regularR u)) (hv.2 _ ((hf.right u).column sep)) g

theorem visible_central (red : G.Reductive) (q : d.RootGroups) (m : Node d) (L : List (Node d))
    (h : CentralWeight d lam) : ∃ f : A, F.Minor lam f ∧ Visible (generators q m L) f := by
  have hd := (d.dominant_iff_simple red lam).mpr fun _ hi => (h ⟨_,hi⟩).ge
  let a := principalMinor red F d lam hd
  have ha : Extreme d lam lam a := principal_extreme red hd
  have hfix (i : Node d) := ha.fixed red (rootAt q i) (node_root i) (h i)
  have hf := neutral_fixed q m L hfix
  refine ⟨a,principalMinor_spec red F d lam hd,?_⟩
  intro v hv g u
  rw [shift,G.commutesLR]
  apply orbit_induction red q (fun ℓ => ℓ a = 0) _ _ (ℓ := v.val.lin.comp (G.regularR u)) _ g
  · intro t ℓ hℓ
    rw [LinearMap.comp_apply,ha.scale,map_smul,hℓ,smul_zero]
  · intro i t ℓ hℓ
    rw [LinearMap.comp_apply,LinearMap.comp_apply,(hfix i).up,(hfix i).down,hℓ]
    exact ⟨rfl,rfl⟩
  exact hv.1 _ ((hf.right u).fixed (G.separating_of_smooth red.smooth))

structure Realization (p : Generators G) (F : G.Flag) (lam : F.P) (f : Vec A) : Prop where
  minor : F.Minor lam (f 7)
  column : p.FieldColumn f
  initial : evaluate (1 : G.Point K) f = lastVector K
  isotropic : form f = 0
  orbit : ColumnOrbit G f

theorem from_columns (red : G.Reductive) (hsat : SimpleSaturated d)
    (q : d.RootGroups) (m : Node d) (L : List (Node d)) {W : F.P → Prop}
    (hex : ∃ x, W x) (hsep : Separates d W)
    (hc : ∀ x, W x → ∃ f, Realization (generators q m L) F x f) :
    Nonempty (_root_.PhaseTwo.Parity.RationalTest G) := by
  let p := generators q m L
  have sep := G.separating_of_smooth red.smooth
  have ht : ChecksTorus d (invisible p) := by
    refine ⟨fun g _ hv => invisible_stable red g hv,?_⟩
    intro v hv hvT
    let χ : F.P →+ K :=
      { toFun := fun a => F.T.dChar a v
        map_zero' := F.T.dChar_zero hvT
        map_add' := F.T.dChar_add hvT }
    apply F.T.dChar_detect hvT
    apply hsep χ
    · intro x hx
      obtain ⟨a,ha,hvis⟩ := visible_central red q m L hx
      exact invisible_kills hv hvT ha hvis d.reflections.one_mem
    intro x hx w hw
    obtain ⟨f,hf⟩ := hc x hx
    exact invisible_kills hv hvT hf.minor (hf.orbit.visible sep hf.column) hw
  have hdet : p.Detects := by
    intro v hv₁ hv₂
    exact ht.zero red hsat (fun _ hf => hf v ⟨hv₁,hv₂⟩)
  obtain ⟨x,hx⟩ := hex
  obtain ⟨f,hf⟩ := hc x hx
  exact hdet.rationalTest (hf.column.column sep) hf.initial hf.isotropic

end
end CharTwo.PhaseTwo.AC
