import Mathlib

open MeasureTheory Function

abbrev LopesOliveiraTransport.Symbol (d : ℕ) := {j : ℕ // j ∈ Finset.Icc 1 d}
abbrev LopesOliveiraTransport.Omega (d : ℕ) := ℕ+ → LopesOliveiraTransport.Symbol d

def LopesOliveiraTransport.shift {d : ℕ} (x : LopesOliveiraTransport.Omega d) :
    LopesOliveiraTransport.Omega d :=
  fun i => x ⟨i.val + 1, by omega⟩

/-- The pullback of the Borel σ-algebra by the shift contains the entire future. -/
def LopesOliveiraTransport.tailSigma {d : ℕ} :
    MeasurableSpace (LopesOliveiraTransport.Omega d) :=
  (inferInstance : MeasurableSpace (LopesOliveiraTransport.Omega d)).comap
    LopesOliveiraTransport.shift

noncomputable def LopesOliveiraTransport.firstIndicator {d : ℕ} (j : LopesOliveiraTransport.Symbol d)
    (x : LopesOliveiraTransport.Omega d) : ℝ :=
  if x 1 = j then 1 else 0

/-- Equation (1), the conditional entropy of the first coordinate given the entire future. -/
noncomputable def LopesOliveiraTransport.niEntropy {d : ℕ}
    (rho : Measure (LopesOliveiraTransport.Omega d)) : ℝ :=
  ∫ x, ∑ j : LopesOliveiraTransport.Symbol d,
    Real.negMulLog ((rho[LopesOliveiraTransport.firstIndicator j |
      LopesOliveiraTransport.tailSigma]) x) ∂rho

/-- Equation (10), with the supremum over all Borel probabilities. -/
noncomputable def LopesOliveiraTransport.niPressure {d : ℕ}
    (phi : LopesOliveiraTransport.Omega d → ℝ) : ℝ :=
  sSup {v | ∃ rho : Measure (LopesOliveiraTransport.Omega d),
    IsProbabilityMeasure rho ∧ v = (∫ x, phi x ∂rho) + LopesOliveiraTransport.niEntropy rho}

private def LopesOliveiraTransport.indexEquiv (d : ℕ) :
    (ℕ → LopesOliveiraTransport.Symbol d) ≃ₜ LopesOliveiraTransport.Omega d where
  toEquiv := Equiv.arrowCongr Equiv.pnatEquivNat.symm (Equiv.refl _)
  continuous_toFun := continuous_pi fun i => continuous_apply (Equiv.pnatEquivNat i)
  continuous_invFun := continuous_pi fun n => continuous_apply (Nat.succPNat n)

/-- Definition 1 gives distance 2⁻ᵏ at the first differing positive index k. -/
noncomputable def LopesOliveiraTransport.distance {d : ℕ}
    (x y : LopesOliveiraTransport.Omega d) : ℝ :=
  letI : MetricSpace (ℕ → LopesOliveiraTransport.Symbol d) :=
    PiNat.metricSpace (E := fun _ => LopesOliveiraTransport.Symbol d)
  dist ((LopesOliveiraTransport.indexEquiv d).symm x)
    ((LopesOliveiraTransport.indexEquiv d).symm y) / 2

def LopesOliveiraTransport.couplings {d : ℕ}
    (nu mu : Measure (LopesOliveiraTransport.Omega d)) :
    Set (Measure (LopesOliveiraTransport.Omega d × LopesOliveiraTransport.Omega d)) :=
  {pi | IsProbabilityMeasure pi ∧ Measure.map Prod.fst pi = nu ∧
    Measure.map Prod.snd pi = mu}

noncomputable def LopesOliveiraTransport.wassersteinOne {d : ℕ}
    (nu mu : Measure (LopesOliveiraTransport.Omega d)) : ℝ :=
  sInf {v | ∃ pi ∈ LopesOliveiraTransport.couplings nu mu,
    v = ∫ p, LopesOliveiraTransport.distance p.1 p.2 ∂pi}

def LopesOliveiraTransport.IsHolder {d : ℕ} (phi : LopesOliveiraTransport.Omega d → ℝ) : Prop :=
  ∃ alpha : ℝ, 0 < alpha ∧ ∃ H : ℝ, 0 ≤ H ∧
    ∀ x y, |phi x - phi y| ≤ H * (LopesOliveiraTransport.distance x y) ^ alpha

/-- A finite measurable partition with null overlaps. -/
def LopesOliveiraTransport.IsPartition {α : Type} [MeasurableSpace α]
    (mu : Measure α) {n : ℕ} (cells : Fin n → Set α) : Prop :=
  (∀ i, MeasurableSet (cells i)) ∧ Pairwise (AEDisjoint mu on cells) ∧
    ⋃ i, cells i = Set.univ

/-- The infimum of normalized entropies of the positive-length iterated joins. -/
noncomputable def LopesOliveiraTransport.partitionEntropyRate {α : Type} [MeasurableSpace α]
    (mu : Measure α) (T : α → α) {n : ℕ} (cells : Fin n → Set α) : ℝ :=
  sInf ((fun k : ℕ =>
    (∑ f : Fin k → Fin n,
      Real.negMulLog (mu (⋂ i : Fin k, (T^[(i : ℕ)]) ⁻¹' cells (f i))).toReal) / k) ''
    Set.Ici 1)

/-- Kolmogorov–Sinai entropy is the supremum over finite measurable partitions. -/
noncomputable def LopesOliveiraTransport.ksEntropy {α : Type} [MeasurableSpace α]
    (mu : Measure α) (T : α → α) : EReal :=
  ⨆ n : ℕ, ⨆ cells : Fin n → Set α,
    ⨆ _ : LopesOliveiraTransport.IsPartition mu cells,
      (LopesOliveiraTransport.partitionEntropyRate mu T cells : EReal)

/-- Classical equilibrium maximizes the potential integral plus KS entropy among invariant laws. -/
def LopesOliveiraTransport.IsClassicalEquilibrium {d : ℕ}
    (phi : LopesOliveiraTransport.Omega d → ℝ)
    (mu : Measure (LopesOliveiraTransport.Omega d)) : Prop :=
  ∃ hm : IsProbabilityMeasure mu, letI := hm
    ∃ _ : MeasurePreserving LopesOliveiraTransport.shift mu mu,
      ∀ rho : Measure (LopesOliveiraTransport.Omega d),
        ∀ hr : IsProbabilityMeasure rho, letI := hr
          ∀ _ : MeasurePreserving LopesOliveiraTransport.shift rho rho,
            ((∫ x, phi x ∂rho : ℝ) : EReal) +
                LopesOliveiraTransport.ksEntropy rho LopesOliveiraTransport.shift ≤
              ((∫ x, phi x ∂mu : ℝ) : EReal) +
                LopesOliveiraTransport.ksEntropy mu LopesOliveiraTransport.shift

/-- The fixed classical equilibrium interpretation of the last question in §8. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℤ, 2 ≤ d → ∀ phi : LopesOliveiraTransport.Omega d.toNat → ℝ,
    LopesOliveiraTransport.IsHolder phi →
    ∃ mu : Measure (LopesOliveiraTransport.Omega d.toNat),
      (LopesOliveiraTransport.IsClassicalEquilibrium phi mu ∧
        ∀ rho, LopesOliveiraTransport.IsClassicalEquilibrium phi rho → rho = mu) ∧
      ∃ c : ℝ, ∀ nu : Measure (LopesOliveiraTransport.Omega d.toNat),
        IsProbabilityMeasure nu →
        LopesOliveiraTransport.wassersteinOne nu mu ≤
          c * Real.sqrt (LopesOliveiraTransport.niPressure phi -
            LopesOliveiraTransport.niEntropy nu - ∫ x, phi x ∂nu)
