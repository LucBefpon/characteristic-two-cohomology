import PhaseTwo.ManuscriptEarlyBorel

/-!
# The height estimate in Lemma 3.4

Use the actual height filtration of the full right-invariant ring.
At each height evaluate the highest coefficients at the identity.
These sections detect the entire quotient by the previous height.
The cocharacters of the central torus imply finiteness of the index
set without changing the height in the bound.
-/

namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag}

/-- The subgroup of torus points contains the images of the central
cocharacters. This condition suffices for the bound, even when the
subgroup is given only on ground-field points. -/
def ContainsCentralTorus (d : F.Data) (T : Subgroup (TorusPoints K F.rank)) : Prop :=
  ∀ v : F.P, (∀ a ∈ d.roots, Lattice.pair a v = 0) → ∀ z : Kˣ, cocharacter v z ∈ T

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} (red : G.Reductive) (d : F.Data)
    (T : Subgroup (TorusPoints K F.rank))

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem labels_finite (hc : ContainsCentralTorus d T) (m : ℤ) :
    {i : F.P | d.Dominant i ∧ (∀ t ∈ T, character i t = 1) ∧ d.height i ≤ m}.Finite := by
  apply (d.finite_proper m).subset
  rintro i ⟨hi,ht,hm⟩
  refine ⟨hi, ?_⟩
  have hv (k : Fin F.rank) : Lattice.pair i (d.central k) = 0 := by
    apply powers_separate (K := K)
    intro z
    rw [← character_pair]
    exact ht _ (hc _ (fun a ha => d.central_root a ha k) z)
  rw [Flag.Data.properHeight, Flag.Data.centralSize,
    Finset.sum_eq_zero (fun k _ => by rw [hv, abs_zero]), add_zero]
  exact hm

include red in
private theorem section_estimate (Z : G.AlgebraAction B) (e : B →ₐ[K] K)
    (test : ∀ (i : F.P) (x : B), x ≠ 0 → d.weights.Highest Z.rep.onPoints i x →
      e x ≠ 0 ∧ d.Dominant i ∧ ∀ t ∈ T, character i t = 1)
    (S : ℤ → Finset F.P)
    (mem : ∀ m i, i ∈ S m ↔ d.Dominant i ∧ (∀ t ∈ T, character i t = 1) ∧ d.height i ≤ m)
    (m : ℤ) :
    Module.Finite K (d.W Z.rep m) ∧
      Module.finrank K (d.W Z.rep m) ≤ ∑ i ∈ S m, Module.finrank K (d.nabla i) := by
  classical
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  obtain ⟨up,down⟩ := ((rank.rootGroups hr).contracts rank.support.positive).rational Z.rep
  let V := d.split Z.rep
  suffices h : ∀ n : ℕ, ∀ j : ℤ, j < n →
      Module.Finite K (d.W Z.rep j) ∧
        Module.finrank K (d.W Z.rep j) ≤ ∑ i ∈ S j, Module.finrank K (d.nabla i) from
    h (m.toNat+1) m (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hz : d.W Z.rep j = ⊥ := by
      by_contra hn
      obtain ⟨i,x,hx,hne,hi⟩ := V.highest up (V.level_stable j) (m := j)
        (fun _ h => V.bound h) hn
      have hle := (test i x hne hi).2.1.nonneg.trans (d.W_weight Z.rep hx hi.1 hne)
      omega
    rw [hz]
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    intro j hj
    obtain ⟨hf,hle⟩ := ih (j-1) (by omega)
    let L := (S j).filter (fun i => d.height i = j)
    have ht (i : L) : d.height i.val = j := (Finset.mem_filter.mp i.property).2
    have hm (i : L) (x : d.W Z.rep j) : d.matrix Z e i.val x.val ∈ d.nabla i.val := by
      have hx : x.val ∈ d.W Z.rep (d.height i.val) := (ht i).symm ▸ x.property
      exact ⟨d.matrix_regular Z e i.val x.val, fun g _ hu => V.matrix_lower down _ hx g hu,
        fun g _ h => V.matrix_torus _ _ x.val g h⟩
    let R := ∀ i : L, d.nabla i.val
    let f : d.W Z.rep j →ₗ[K] R := LinearMap.pi fun i =>
      ((d.matrix Z e i.val).domRestrict _).codRestrict _ (hm i)
    have hk (x : f.ker) : x.val.val ∈ d.W Z.rep (j-1) := by
      intro g i hi
      change j-1 < d.height i at hi
      by_cases hi' : j < d.height i
      · exact x.val.property g i hi'
      have he : d.height i = j := by omega
      by_contra hn
      rw [AlgebraAction.act_rep] at hn
      obtain ⟨hne, hdom, htor⟩ := test i _ hn
        (V.proj_highest up (d.W_act Z x.val.property g) he)
      have hiL : i ∈ L := Finset.mem_filter.mpr
        ⟨(mem j i).mpr ⟨hdom, htor, he.le⟩, he⟩
      have h0 : d.matrix Z e i x.val.val = 0 :=
        congrArg Subtype.val (congrFun (show f x.val = 0 from x.property) ⟨i,hiL⟩)
      have hv := congrFun h0 g⁻¹
      rw [Flag.Data.matrix_apply, inv_inv] at hv
      exact hne hv
    let inc : f.ker →ₗ[K] d.W Z.rep (j-1) :=
      (((d.W Z.rep j).subtype).comp f.ker.subtype).codRestrict _ hk
    have hi : Function.Injective inc :=
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : d.W Z.rep (j-1) => z.val) h))
    let : ∀ i : L, Module.Finite K (d.nabla i.val) := fun i => d.nabla_any_finite red i.val
    let : Module.Finite K R := Module.Finite.pi
    obtain ⟨hf', hle'⟩ := Symbol.rank_from_kernel f inc hi
    have he : Module.finrank K R = ∑ i ∈ L, Module.finrank K (d.nabla i) := by
      unfold R
      rw [Module.finrank_pi_fintype]
      exact Finset.sum_attach _ (fun i => Module.finrank K (d.nabla i))
    have hu : S j = S (j-1) ∪ L := by
      ext i
      simp only [L, Finset.mem_union, Finset.mem_filter, mem]
      grind
    have hd : Disjoint (S (j-1)) L := by
      rw [Finset.disjoint_left]
      intro i h₁ h₂
      have h := ((mem _ _).mp h₁).2.2
      have h' := (Finset.mem_filter.mp h₂).2
      omega
    rw [hu, Finset.sum_union hd, ← he]
    exact ⟨hf', hle'.trans (Nat.add_le_add_right hle _)⟩

include red in
/-- The printed estimate for every subtorus in the stabilizer containing
the central torus. The displayed summation set lists precisely the
dominant weights of the given height bound trivial on that subtorus. -/
theorem lemma3_4_bound (h : BorelOpen X y F)
    (ht : ∀ t ∈ T, F.T.τ t ∈ X.stabilizer y) (hc : ContainsCentralTorus d T) (m : ℤ) :
    ∃ I : Finset F.P,
      (∀ i, i ∈ I ↔ d.Dominant i ∧ (∀ t ∈ T, character i t = 1) ∧ d.height i ≤ m) ∧
      Module.Finite K (d.W (X.coverAction y red.smooth).rep m) ∧
      Module.finrank K (d.W (X.coverAction y red.smooth).rep m) ≤
        ∑ i ∈ I, Module.finrank K (d.nabla i) := by
  let S := fun j => (labels_finite d T hc j).toFinset
  have mem (j : ℤ) (i : F.P) :
      i ∈ S j ↔ d.Dominant i ∧ (∀ t ∈ T, character i t = 1) ∧ d.height i ≤ j :=
    Set.Finite.mem_toFinset _
  let Z := X.coverAction y red.smooth
  refine ⟨S m, mem m, section_estimate red d T Z (X.coverPoint y) ?_ S mem m⟩
  intro i x hn hi
  have act (g : G.Point K) :
      G.regularL g x.val = (Z.rep.onPoints g x).val := by
    rw [← G.leftRegular_points, AlgebraAction.act_rep, AlgebraAction.act_rep]
    exact AlgebraAction.Equivariant.on_act (X.cover_inclusion y red.smooth) g x
  have hv : d.weights.Highest G.regularL i x.val := by
    refine ⟨fun t ht => ?_, fun u hu => ?_⟩
    · rw [act, (d.weights.mem_eig _).mp hi.1 t ht]
      rfl
    rw [act, hi.2 u hu]
  obtain ⟨he,hdom,htor⟩ := lemma3_4_weight red d h x.property
    (fun he => hn (Subtype.ext he)) hv
  exact ⟨he,hdom,fun t h' => htor t (ht t h')⟩

end
end PhaseTwo.Manuscript
