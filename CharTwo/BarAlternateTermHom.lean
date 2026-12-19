import CharTwo.BarAlternateProduct

/-!
# The degreewise kernel modulo image formula

Here we start with the individual modules Hom(ground,Iⁿ), their
differential given by postcomposition, and the literal quotient of
the kernel by the image of the preceding differential. Degree zero
has zero incoming image. A linear equivalence compares this quotient
with the homogeneous summand in the endomorphism algebra.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    (R S : Model ε)


abbrev TermHom (n : ℕ) := Ground ε →ₗ[A] R.term n

def homD (n : ℕ) : R.TermHom n →ₗ[K] R.TermHom (n+1) where
  toFun z := (R.step n).comp z
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' c z := LinearMap.ext fun x => (R.step n).map_smul_of_tower c (z x)

theorem homD_apply (n : ℕ) (z : R.TermHom n) (c : Ground ε) :
    ((R.homD n z) c).val = R.d (z c).val := rfl

theorem homD_sq (n : ℕ) (z : R.TermHom n) : R.homD (n+1) (R.homD n z) = 0 :=
  LinearMap.ext fun c => Subtype.ext (R.d_sq (z c).val)

abbrev TermCycles (q : ℕ) := LinearMap.ker (R.homD q)

def incoming (q : ℕ) : R.TermHom q →ₗ[K] R.TermCycles (q+1) :=
  (R.homD q).codRestrict _ fun z => LinearMap.mem_ker.mpr (R.homD_sq q z)

def termBoundaries : (q : ℕ) → Submodule K (R.TermCycles q)
  | 0 => ⊥
  | q+1 => LinearMap.range (R.incoming q)

/-- The explicit instance argument fixes the additive group on the
kernel of a linear map between the nested Hom modules. -/
abbrev TermCohomology (q : ℕ) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := K) (M := R.TermCycles q)) (R.termBoundaries q)

def termClass (q : ℕ) :=
  Submodule.mkQ (R := K) (M := R.TermCycles q) (R.termBoundaries q)

def cyclesEquiv (q : ℕ) : R.TermCycles q ≃ₗ[K] R.Z q where
  toFun z := ⟨(R.term q).subtype.comp z.val,fun c => (z.val c).property,
    fun c => congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp z.property) c)⟩
  invFun z := ⟨z.val.codRestrict _ z.property.1,LinearMap.mem_ker.mpr
    (LinearMap.ext fun c => Subtype.ext (z.property.2 c))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cyclesEquiv_apply (q : ℕ) (z : R.TermCycles q) (c : Ground ε) :
    (R.cyclesEquiv q z).val c = (z.val c).val := rfl

theorem cyclesEquiv_boundaries (q : ℕ) :
    (R.termBoundaries q).map (R.cyclesEquiv q).toLinearMap = R.B q := by
  cases q with
  | zero =>
    rw [termBoundaries,Submodule.map_bot]
    exact le_antisymm bot_le fun z hz => (R.mem_B_zero z).mp hz
  | succ n =>
    rw [termBoundaries]
    apply le_antisymm
    · rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
      exact (R.mem_B_succ n _).mpr ⟨w,fun _ => rfl⟩
    intro z hz
    obtain ⟨w,hw⟩ := (R.mem_B_succ n z).mp hz
    exact ⟨R.incoming n w,⟨w,rfl⟩,Subtype.ext (LinearMap.ext hw)⟩

def termEquiv (q : ℕ) :=
  Submodule.Quotient.equiv (R := K) (M := R.TermCycles q) (R.termBoundaries q) (R.B q)
    (R.cyclesEquiv q) (R.cyclesEquiv_boundaries q)

theorem termEquiv_apply (q : ℕ) (z : R.TermCycles q) :
    R.termEquiv q (R.termClass q z) = R.classOf q (R.cyclesEquiv q z) := rfl

variable [CharP K 2]

def termDerived (q : ℕ) : R.TermCohomology q ≃ₗ[K] R.grade q :=
  (R.termEquiv q).trans (R.cohomologyEquiv q).symm

theorem termDerived_apply {q : ℕ} (z : R.TermCycles q) (F : R.cycles) (hF : R.Raises R F.val q)
    (he : ∀ c, F.val (R.start c) = (z.val c).val) :
    (R.termDerived q (R.termClass q z)).val = R.cls F := by
  have h : R.cyclesEquiv q z = R.restrict F hF :=
    Subtype.ext (LinearMap.ext fun c => (he c).symm)
  exact (congrArg (R.fromHom q) ((R.termEquiv_apply q z).trans
    (congrArg (R.classOf q) h))).trans (R.fromHom_restrict F hF)

theorem termLift {q : ℕ} (z : R.TermCycles q) :
    ∃ F : R.cycles, R.Raises R F.val q ∧
      (∀ c, F.val (R.start c) = (z.val c).val) ∧
      (R.termDerived q (R.termClass q z)).val = R.cls F := by
  obtain ⟨F,hF,h⟩ := R.restrict_surjective (R.cyclesEquiv q z)
  have he : ∀ c, F.val (R.start c) = (z.val c).val :=
    fun c => LinearMap.congr_fun (congrArg Subtype.val h) c
  exact ⟨F,hF,he,R.termDerived_apply z F hF he⟩

theorem termComposition {p q : ℕ} (z : R.TermCycles p) (w : R.TermCycles q)
    (F : R.cycles) (hF : R.Raises R F.val p) (he : ∀ c, F.val (R.start c) = (z.val c).val)
    (v : R.TermCycles (p+q)) (hv : ∀ c, (v.val c).val = F.val (w.val c).val) :
    (R.termDerived _ (R.termClass _ v)).val =
      (R.termDerived _ (R.termClass _ z)).val *
      (R.termDerived _ (R.termClass _ w)).val := by
  obtain ⟨G,hG,hg,hG'⟩ := R.termLift w
  rw [R.termDerived_apply z F hF he,hG',← map_mul]
  exact R.termDerived_apply v (F*G) (hF.comp hG) (fun c =>
    (congrArg F.val (hg c)).trans (hv c).symm)

def termPost {p q : ℕ} (F : R.cycles) (hF : R.Raises R F.val p) (w : R.TermCycles q) :
    R.TermCycles (p+q) := (R.cyclesEquiv _).symm (R.post F hF (R.cyclesEquiv _ w))

theorem termPost_apply {p q : ℕ} (F : R.cycles) (hF : R.Raises R F.val p)
    (w : R.TermCycles q) (c : Ground ε) :
    ((R.termPost F hF w).val c).val = F.val (w.val c).val := rfl

theorem term_product {p q : ℕ} (z : R.TermCycles p) (w : R.TermCycles q)
    (F : R.cycles) (hF : R.Raises R F.val p) (he : ∀ c, F.val (R.start c) = (z.val c).val) :
    (R.termDerived _ (R.termClass _ (R.termPost F hF w))).val =
      (R.termDerived _ (R.termClass _ z)).val * (R.termDerived _ (R.termClass _ w)).val :=
  R.termComposition z w F hF he _ (R.termPost_apply F hF w)

theorem term_natural {q : ℕ} (u : R.Comparison S) (z : R.TermCycles q)
    (w : S.TermCycles q) (hw : ∀ c, (w.val c).val = u.map (z.val c).val) :
    R.equiv S (R.termDerived q (R.termClass q z)).val =
      (S.termDerived q (S.termClass q w)).val := by
  have he : S.cyclesEquiv q w = u.onCycles (R.cyclesEquiv q z) :=
    Subtype.ext (LinearMap.ext hw)
  have hn := congrArg (S.fromHom q) ((u.natural (R.cyclesEquiv q z)).trans
    (congrArg (S.classOf q) he.symm))
  exact (R.fromHom_transport S _).symm.trans hn

end
end CharTwo.Bar.Alternate.Model
