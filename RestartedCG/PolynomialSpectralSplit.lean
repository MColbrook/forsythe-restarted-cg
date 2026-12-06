module

public import RestartedCG.PolynomialSpectralSplitStatement

@[expose] public section


namespace ForsytheCG

open Polynomial

theorem polynomialSpectralSplitting : PolynomialSpectralSplitting.{u,v} := by
  intro K _ A _ _ L p q hpq hXq hAnn
  obtain ⟨a, b, hab⟩ := hpq
  obtain ⟨c, d, hcd⟩ := hXq
  let e : K[X] →ₐ[K] A := aeval L
  let P := e (b * q)
  let Q := e (a * p)
  let U := e (c * (a * p))
  have hZero (f : K[X]) (hf : p * q ∣ f) : e f = 0 := by
    obtain ⟨g, rfl⟩ := hf
    rw [map_mul]
    change aeval L (p * q) * e g = 0
    rw [hAnn, zero_mul]
  have hPQ : P * Q = 0 := by
    change e (b * q) * e (a * p) = 0
    rw [← map_mul]
    exact hZero _ ⟨b * a, by ring⟩
  have hEvalComm (f g : K[X]) : Commute (e f) (e g) := by
    show e f * e g = e g * e f
    rw [← map_mul, ← map_mul, mul_comm]
  have hQP : Q * P = 0 := ((hEvalComm _ _).eq).trans hPQ
  have hSum : P + Q = 1 := by
    change e (b * q) + e (a * p) = 1
    rw [← map_add, add_comm, hab, map_one]
  have hP : P * P = P := by
    have h := congrArg (fun x : A ↦ P * x) hSum
    simpa only [mul_add, hPQ, add_zero, mul_one] using h
  have hQ : Q * Q = Q := by
    have h := congrArg (fun x : A ↦ Q * x) hSum
    simpa only [mul_add, hQP, zero_add, mul_one] using h
  have hEvalX : e X = L := aeval_X L
  have hLC (f : K[X]) : Commute L (e f) := hEvalX ▸ hEvalComm X f
  have hpP : aeval L p * P = 0 := by
    change e p * e (b * q) = 0
    rw [← map_mul]
    exact hZero _ ⟨b, by ring⟩
  have hqQ : aeval L q * Q = 0 := by
    change e q * e (a * p) = 0
    rw [← map_mul]
    exact hZero _ ⟨a, by ring⟩
  have hLU : L * U = Q := by
    change L * e (c * (a * p)) = e (a * p)
    rw [← hEvalX, ← map_mul]
    have hsub : X * (c * (a * p)) - a * p = -(p * q) * (a * d) := by
      calc
        X * (c * (a * p)) - a * p = (c * X - 1) * (a * p) := by ring
        _ = -(p * q) * (a * d) := by rw [← hcd]; ring
    apply sub_eq_zero.mp
    rw [← map_sub, hsub, map_mul, map_neg]
    change -(aeval L (p * q)) * e (a * d) = (0 : A)
    rw [hAnn, neg_zero, zero_mul]
  have hQU : Q * U = U := by
    change Q * e (c * (a * p)) = e (c * (a * p))
    rw [map_mul]
    change Q * (e c * Q) = e c * Q
    rw [← mul_assoc, (hEvalComm (a * p) c).eq, mul_assoc, hQ]
  exact ⟨⟨P, Q, U, hSum, hP, hQ, hPQ, hLC _, hLC _, hLC _, hpP, hqQ, hLU, hQU⟩⟩

end ForsytheCG
