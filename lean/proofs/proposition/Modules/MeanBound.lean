import TensorPSD

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace Overlap

theorem tensor_mean_ge (D X Y : M d) (hD : D.IsHermitian)
    (hX : X.IsHermitian) (hY : Y.PosSemidef) (hXY : X*Y=1) (hYX : Y*X=1) (n : ℕ) :
    tensor (D*D) n ≤ (1/2:ℂ) • (tensor (D*X*D) n + tensor (D*Y*D) n) := by
  have hT : (tensor D n).IsHermitian := by
    rw [Matrix.IsHermitian,← tensor_star,hD.eq]
  have hTX : (tensor X n).IsHermitian := by
    rw [Matrix.IsHermitian,← tensor_star,hX.eq]
  have h := mean_ge_identity (tensor X n) (tensor Y n) hTX (tensor_psd Y hY n)
    (by rw [← tensor_mul,hXY,tensor_one]) (by rw [← tensor_mul,hYX,tensor_one])
  have hh := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same (tensor D n)
  rw [hT.eq] at hh
  have he : tensor D n * ((1/2:ℂ) • (tensor X n + tensor Y n) - 1) * tensor D n =
      (1/2:ℂ) • (tensor (D*X*D) n + tensor (D*Y*D) n) - tensor (D*D) n := by
    simp only [tensor_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
  rw [he] at hh
  exact sub_nonneg.mp hh.nonneg

theorem mean_psd (A B : M d) (hA : A.PosSemidef) (hB : B.PosSemidef) (n:ℕ) :
    ((1/2:ℂ) • (tensor A n+tensor B n)).PosSemidef := by
  apply (Matrix.PosSemidef.add (tensor_psd A hA n) (tensor_psd B hB n)).smul
  rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
  exact_mod_cast (by norm_num : (0:ℝ)≤1/2)

theorem spectral_half {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    cfc (fun t : ℝ => if t=0 then 0 else t^(1/2:ℝ)) A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg,cfcₙ_eq_cfc]
  · apply cfc_congr
    intro t _
    by_cases ht:t=0
    · simp [ht]
    · simp [ht,Real.sqrt_eq_rpow]

open scoped Matrix.Norms.L2Operator in
theorem sqrt_diag_le {I : Type*} [Fintype I] [DecidableEq I]
    (A C : Matrix I I ℂ) (h : C≤A) (i:I) :
    (CFC.sqrt C i i).re ≤ (CFC.sqrt A i i).re := by
  have hh := CFC.monotone_sqrt h
  have hP := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)).diag_nonneg (i:=i)
  have he := Complex.nonneg_iff.mp hP
  simpa using he.1

end Overlap
