-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Entropy.LopesOliveiraWassersteinRefutation

open MeasureTheory D5.S3.Entropy.KolmogorovSinai

private theorem lopesOliveiraKsEntropy_eq {α : Type} [MeasurableSpace α]
    {mu : Measure α} [IsProbabilityMeasure mu] {T : α → α}
    (hT : MeasurePreserving T mu mu) :
    ksEntropy hT = LopesOliveiraTransport.ksEntropy mu T := by
  have rate_eq {n : ℕ} (P : MeasurePartition mu (Fin n)) :
      ksEntropyPartition hT P =
        LopesOliveiraTransport.partitionEntropyRate mu T P.cells := by
    simp only [ksEntropyPartition, Subadditive.lim] <;> rfl
  unfold ksEntropy LopesOliveiraTransport.ksEntropy
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun P => ?_
    rw [rate_eq P]
    have hP : LopesOliveiraTransport.IsPartition mu P.cells :=
      ⟨P.measurable, P.aedisjoint, P.cover⟩
    exact le_iSup_of_le n (le_iSup_of_le P.cells (le_iSup_of_le hP le_rfl))
  · refine iSup_le fun n => iSup_le fun cells => iSup_le fun hP => ?_
    let P : MeasurePartition mu (Fin n) := ⟨cells, hP.1, hP.2.1, hP.2.2⟩
    change (LopesOliveiraTransport.partitionEntropyRate mu T P.cells : EReal) ≤ _
    rw [← rate_eq P]
    exact le_iSup_of_le n (le_iSup_of_le P le_rfl)

private theorem lopesOliveiraClassicalEquilibrium_iff {d : ℕ}
    (phi : LopesOliveiraTransport.Omega d → ℝ)
    (mu : Measure (LopesOliveiraTransport.Omega d)) :
    LopesOliveiraTransport.IsClassicalEquilibrium phi mu ↔
      D5.S3.Entropy.LopesOliveiraWassersteinRefutation.IsClassicalEquilibrium phi mu := by
  have hShift :
      @LopesOliveiraTransport.shift d = @D5.S3.Entropy.LopesOliveiraSource.shift d := by
    rfl
  simp only [LopesOliveiraTransport.IsClassicalEquilibrium,
    D5.S3.Entropy.LopesOliveiraWassersteinRefutation.IsClassicalEquilibrium,
    lopesOliveiraKsEntropy_eq, hShift]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Entropy.LopesOliveiraWassersteinRefutation.result
  intro d hd phi hphi
  obtain ⟨mu, ⟨heq, hUnique⟩, c, hBound⟩ := h d hd phi hphi
  refine ⟨mu, ⟨(lopesOliveiraClassicalEquilibrium_iff phi mu).mp heq, ?_⟩, c, ?_⟩
  · intro rho hrho
    exact hUnique rho ((lopesOliveiraClassicalEquilibrium_iff phi rho).mpr hrho)
  · intro nu hnu
    exact hBound nu hnu
