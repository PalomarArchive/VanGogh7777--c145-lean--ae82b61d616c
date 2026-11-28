module

public import Mathlib

/-! Fixed model for the six compared C145 v0.7 statements. -/

/- Theorem 3 and Theorem 8 -/

@[expose] public section

noncomputable section

namespace C145V07.Graph

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

attribute [local instance 1001]
  NormedAddCommGroup.toAddCommGroup
  AddCommGroup.toAddCommMonoid
  NormedSpace.toModule
  PseudoMetricSpace.toUniformSpace
  UniformSpace.toTopologicalSpace

abbrev State (n : ℕ) := Fin (n + 1) → ℝ
abbrev Time (T : ℝ) := Icc (0 : ℝ) T
abbrev Input (T : ℝ) := C(Time T, ℝ)
abbrev Path (n : ℕ) (T : ℝ) := C(Time T, State n)

def endTime (T : ℝ) (hT : 0 < T) : Time T :=
  ⟨T, hT.le, le_rfl⟩

def extendInput {T : ℝ} (hT : 0 < T) (f : Input T) (s : ℝ) : ℝ :=
  f (projIcc 0 T hT.le s)

def extendPath {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u : Path n T) (s : ℝ) : State n :=
  u (projIcc 0 T hT.le s)

def restrictInput (T : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : Input T :=
  ⟨fun t => g t, hg.comp continuous_subtype_val⟩

def observe {n : ℕ} (b x : State n) : ℝ := ∑ v, b v * x v

def rawFirst {n : ℕ} {T : ℝ} (b : State n)
    (R : Input T → Path n T) (g : Input T) (t : Time T) : ℝ :=
  deriv (fun ε : ℝ => observe b (R (ε • g) t)) 0

def rawMixed {n : ℕ} {T : ℝ} (b : State n)
    (R : Input T → Path n T) (g h : Input T) (t : Time T) : ℝ :=
  (1 / 2 : ℝ) * deriv
    (fun ε : ℝ => deriv (fun δ : ℝ => observe b (R (ε • g + δ • h) t)) 0) 0

def SmoothTemporalTest (T : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo (0 : ℝ) T

section WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def laplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => ∑ u, W v u) - W

def supportGraph (W : Matrix V V ℝ) (hs : W.IsSymm) : SimpleGraph V where
  Adj v u := v ≠ u ∧ 0 < W v u
  symm := ⟨by intro v u h; exact ⟨h.1.symm, by rw [hs.apply]; exact h.2⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

def KrylovCyclic (A : Matrix V V ℝ) (b : V → ℝ) : Prop :=
  Submodule.span ℝ (Set.range (fun k : ℕ => A^k *ᵥ b)) = ⊤

end WeightedGraph

def generator {n : ℕ} (μ : ℝ) (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := -μ • 1 - laplacian W

def graphVectorField {n : ℕ} (μ : ℝ)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : State n)
    (f : ℝ → ℝ) (t : ℝ) (x : State n) : State n :=
  fun v => (∑ w, generator μ W v w * x w) + x v ^ 2 + b v * f t

def IsGraphResponse {n : ℕ} {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : State n)
    (R : Input T → Path n T) : Prop :=
  R 0 = 0 ∧ ∀ᶠ f in 𝓝 (0 : Input T),
    extendPath hT (R f) 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath hT (R f))
        (graphVectorField μ W b (extendInput hT f) t (extendPath hT (R f) t))
        (Set.Icc (0 : ℝ) T) t

def NonGroundDecayBand {m : ℕ} (μ : ℝ)
    (W : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (ell u : ℝ) : Prop :=
  ∀ (r : ℝ) (x : Fin (m+1) → ℝ), x≠0 →
    generator μ W *ᵥ x=(-r) • x → r≠μ → ell≤r ∧ r≤u

section SourceCriterion

variable {n : ℕ}

def centeredPort (b : Fin (n+1) → ℝ) (v : Fin (n+1)) : ℝ :=
  b v - (∑ w, b w)/(n+1 : ℝ)

end SourceCriterion

def TerminalJetsAgree {m n : ℕ} {T : ℝ} (hT : 0 < T)
    (b0 : State m) (R0 : Input T → Path m T)
    (b1 : State n) (R1 : Input T → Path n T) : Prop :=
  (∀ (g : ℝ → ℝ) (hg : SmoothTemporalTest T g),
    rawFirst b0 R0 (restrictInput T g hg.1.continuous) (endTime T hT) =
      rawFirst b1 R1 (restrictInput T g hg.1.continuous) (endTime T hT)) ∧
  (∀ (g h : ℝ → ℝ) (hg : SmoothTemporalTest T g) (hh : SmoothTemporalTest T h),
    rawMixed b0 R0 (restrictInput T g hg.1.continuous) (restrictInput T h hh.1.continuous)
        (endTime T hT) =
      rawMixed b1 R1 (restrictInput T g hg.1.continuous) (restrictInput T h hh.1.continuous)
        (endTime T hT))

def ColumnOrthonormal {n : ℕ}
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  ∀ i j, (∑ v, Q v i * Q v j) = if i = j then 1 else 0

def modalOverlap {n : ℕ}
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ v, b v * Q v i

def spectralGenerator {n : ℕ}
    (lam : Fin (n + 1) → ℝ)
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun v u => -(∑ i, lam i * Q v i * Q u i)

def decayLaplacian {n : ℕ}
    (μ : ℝ) (lam : Fin (n + 1) → ℝ)
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun v u => -spectralGenerator lam Q v u -
    μ * (if v = u then 1 else 0)

structure OrientedRealization {n : ℕ} (μ : ℝ)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : Fin (n+1) → ℝ) where
  Q : Fin (n+1) → Fin (n+1) → ℝ
  rates : Fin (n+1) → ℝ
  c : ℝ
  orthonormal : ColumnOrthonormal Q
  ground : ∀ v, Q v 0 = c
  simple : Function.Injective rates
  ground_rate : rates 0 = μ
  higher : ∀ i : Fin n, μ < rates i.succ
  positive_overlap : ∀ i, 0 < modalOverlap Q b i
  eigenvectors : ∀ i, generator μ W *ᵥ (fun v => Q v i) =
    (-rates i) • (fun v => Q v i)
  original_generator : spectralGenerator rates Q = generator μ W
  original_laplacian : decayLaplacian μ rates Q = laplacian W

section JointCriterion

variable {n : ℕ}

/-- Full positive decay matrix is the negative of the generator. -/
def shiftedDecayAction (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (ell w : ℝ) (x : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun v => (-(A.mulVec x) v-ell*x v)/w

def physicalKrylov (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (b : Fin (n+1) → ℝ) (ell w : ℝ) : Fin 3 → Fin (n+1) → ℝ :=
  ![centeredPort b, shiftedDecayAction A ell w (centeredPort b),
    shiftedDecayAction A ell w (shiftedDecayAction A ell w (centeredPort b))]

def momentVector (a t : Fin n → ℝ) (p : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => a i * t i ^ p)

def quadraticMomentSpace (a t : Fin n → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {momentVector a t 0, momentVector a t 1, momentVector a t 2}

def projectionResidual (a t : Fin n → ℝ) (p : ℕ) : EuclideanSpace ℝ (Fin n) :=
  momentVector a t p - (quadraticMomentSpace a t).starProjection (momentVector a t p)

def kappa (a t : Fin n → ℝ) (p : ℕ) : ℝ := ‖projectionResidual a t p‖

def jointNumerator (a t : Fin n → ℝ) (theta : ℝ) : Fin 3 → ℝ :=
  ![kappa a t 3, kappa a t 4+theta*kappa a t 3,
    kappa a t 5+theta*kappa a t 4+(theta^2+4*theta+1)*kappa a t 3]

def jointBeta (a t : Fin n → ℝ) (theta : ℝ) (r : Fin 3) : ℝ :=
  jointNumerator a t theta r/(theta-1)^3

def jointBetaSq (a t : Fin n → ℝ) (theta : ℝ) : ℝ :=
  ∑ r : Fin 3, jointBeta a t theta r^2

def jointBetaNorm (a t : Fin n → ℝ) (theta : ℝ) : ℝ :=
  Real.sqrt (jointBetaSq a t theta)

end JointCriterion

def signatureSq {ι ρ : Type*} [Fintype ρ] (h : ρ → ι → ℝ) (j k : ι) : ℝ :=
  ∑ r, (h r j - h r k)^2

def SameGraphAndPort {m n : ℕ} (μ : ℝ)
    (W0 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (W1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b0 : State m) (b1 : State n) : Prop :=
  m = n ∧ ∃ π : Fin (m+1) ≃ Fin (n+1),
    (∀ v u, generator μ W1 (π v) (π u) = generator μ W0 v u) ∧
    (∀ v, b1 (π v) = b0 v) ∧
    (∀ v u, laplacian W1 (π v) (π u) = laplacian W0 v u)

end C145V07.Graph
end
end

/- Explicit six-vertex source -/

@[expose] public section

noncomputable section

namespace C145SixVertexPilot

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

attribute [local instance 1001]
  NormedAddCommGroup.toAddCommGroup
  AddCommGroup.toAddCommMonoid
  NormedSpace.toModule
  PseudoMetricSpace.toUniformSpace
  UniformSpace.toTopologicalSpace

abbrev State (n : ℕ) := Fin (n + 1) → ℝ
abbrev Time (T : ℝ) := Icc (0 : ℝ) T
abbrev Input (T : ℝ) := C(Time T, ℝ)
abbrev Path (n : ℕ) (T : ℝ) := C(Time T, State n)

def endTime (T : ℝ) (hT : 0 < T) : Time T :=
  ⟨T, hT.le, le_rfl⟩

def extendInput {T : ℝ} (hT : 0 < T) (f : Input T) (s : ℝ) : ℝ :=
  f (projIcc 0 T hT.le s)

def extendPath {n : ℕ} {T : ℝ} (hT : 0 < T)
    (u : Path n T) (s : ℝ) : State n :=
  u (projIcc 0 T hT.le s)

def restrictInput (T : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : Input T :=
  ⟨fun t => g t, hg.comp continuous_subtype_val⟩

def observe {n : ℕ} (b x : State n) : ℝ := ∑ v, b v * x v

def rawFirst {n : ℕ} {T : ℝ} (b : State n)
    (R : Input T → Path n T) (g : Input T) (t : Time T) : ℝ :=
  deriv (fun ε : ℝ => observe b (R (ε • g) t)) 0

def rawMixed {n : ℕ} {T : ℝ} (b : State n)
    (R : Input T → Path n T) (g h : Input T) (t : Time T) : ℝ :=
  (1 / 2 : ℝ) * deriv
    (fun ε : ℝ => deriv (fun δ : ℝ => observe b (R (ε • g + δ • h) t)) 0) 0

def SmoothTemporalTest (T : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo (0 : ℝ) T

section WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def laplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => ∑ u, W v u) - W

def supportGraph (W : Matrix V V ℝ) (hs : W.IsSymm) : SimpleGraph V where
  Adj v u := v ≠ u ∧ 0 < W v u
  symm := ⟨by intro v u h; exact ⟨h.1.symm, by rw [hs.apply]; exact h.2⟩⟩
  loopless := ⟨by intro v h; exact h.1 rfl⟩

def KrylovCyclic (A : Matrix V V ℝ) (b : V → ℝ) : Prop :=
  Submodule.span ℝ (Set.range (fun k : ℕ => A^k *ᵥ b)) = ⊤

end WeightedGraph

def generator {n : ℕ} (μ : ℝ) (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := -μ • 1 - laplacian W

def graphVectorField {n : ℕ} (μ : ℝ)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : State n)
    (f : ℝ → ℝ) (t : ℝ) (x : State n) : State n :=
  fun v => (∑ w, generator μ W v w * x w) + x v ^ 2 + b v * f t

def IsGraphResponse {n : ℕ} {T : ℝ} (hT : 0 < T) (μ : ℝ)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : State n)
    (R : Input T → Path n T) : Prop :=
  R 0 = 0 ∧ ∀ᶠ f in 𝓝 (0 : Input T),
    extendPath hT (R f) 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath hT (R f))
        (graphVectorField μ W b (extendInput hT f) t (extendPath hT (R f) t))
        (Set.Icc (0 : ℝ) T) t

def TerminalJetsAgree {m n : ℕ} {T : ℝ} (hT : 0 < T)
    (b0 : State m) (R0 : Input T → Path m T)
    (b1 : State n) (R1 : Input T → Path n T) : Prop :=
  (∀ (g : ℝ → ℝ) (hg : SmoothTemporalTest T g),
    rawFirst b0 R0 (restrictInput T g hg.1.continuous) (endTime T hT) =
      rawFirst b1 R1 (restrictInput T g hg.1.continuous) (endTime T hT)) ∧
  (∀ (g h : ℝ → ℝ) (hg : SmoothTemporalTest T g) (hh : SmoothTemporalTest T h),
    rawMixed b0 R0 (restrictInput T g hg.1.continuous) (restrictInput T h hh.1.continuous)
        (endTime T hT) =
      rawMixed b1 R1 (restrictInput T g hg.1.continuous) (restrictInput T h hh.1.continuous)
        (endTime T hT))

def helmert : Fin 6 → Fin 6 → ℝ :=
  !![1,1,1,1,1,1; 1,-1,1,1,1,1; 1,0,-2,1,1,1;
     1,0,0,-3,1,1; 1,0,0,0,-4,1; 1,0,0,0,0,-5]
def gramWeight : Fin 6 → ℝ := ![6,2,6,12,20,30]
def port : Fin 6 → ℝ := ![99/101,20/101,0,0,0,0]
def literalRates : Fin 6 → ℝ := ![1,20,21,22,23,24]
def literalGenerator : Matrix (Fin 6) (Fin 6) ℝ :=
  fun v u => -(∑ i, literalRates i * helmert v i * helmert u i / gramWeight i)
def edgeWeight : Matrix (Fin 6) (Fin 6) ℝ := literalGenerator - Matrix.diagonal (fun v => literalGenerator v v)

end C145SixVertexPilot
end
end

/- Lemma 6, Lemma 9 and Theorem 10 -/

@[expose] public section

/-! Exact physical slice rigidity, ideal positive-transfer sampling, and
stability with fixed calibration in the C145 v0.7 manuscript. -/

noncomputable section

namespace C145V07.Tensor

open scoped BigOperators

section Coordinates

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- Coordinatewise multiplication in the vertex basis. -/
def coordinateTensor (i j k : ι) : ℝ :=
  if i = j ∧ j = k then 1 else 0

/-- The competitor multiplication tensor in the same vertex basis. -/
def competitorTensor (Q : Matrix ι ι ℝ) (i j k : ι) : ℝ :=
  ∑ v, Q i v * Q j v * Q k v

def physicalDifference (Q : Matrix ι ι ℝ) (i j k : ι) : ℝ :=
  competitorTensor Q i j k - coordinateTensor i j k

def tensorSlice (E : ι → ι → ι → ℝ) (h : ι → ℝ) : Matrix ι ι ℝ :=
  fun j k => ∑ i, h i * E i j k

/-- Unweighted squared Frobenius norm, summed over all ordered triples. -/
def tensorSq (E : ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, E i j k ^ 2

def matrixSq (R : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, R i j ^ 2

def signatureSq (h : ρ → ι → ℝ) (j k : ι) : ℝ :=
  ∑ r, (h r j - h r k) ^ 2

def sliceSq (E : ι → ι → ι → ℝ) (h : ρ → ι → ℝ) : ℝ :=
  ∑ r, matrixSq (tensorSlice E (h r))

end Coordinates

abbrev TensorCoordinates (N : ℕ) := Fin N → Fin N → Fin N → ℝ
abbrev TensorSpace (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin N × Fin N)

variable {N n : ℕ} {ρ : Type*} [Fintype ρ]

def columnOrthonormal (Q : Fin (n+1) → Fin (n+1) → ℝ) : Prop :=
  ∀ i j, (∑ v, Q v i * Q v j) = if i = j then 1 else 0

def cubicTensor (Q : Fin (n+1) → Fin (n+1) → ℝ) (i j k : Fin (n+1)) : ℝ :=
  ∑ v, Q v i * Q v j * Q v k

/-- Signed vertex-port overlap with the corresponding frame column. -/
def modalOverlap (Q : Fin (n+1) → Fin (n+1) → ℝ)
    (b : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ v, b v * Q v i

def toTensor (E : TensorSpace N) : TensorCoordinates N :=
  fun i j k => E (i,j,k)

def tensorEntry (E : TensorCoordinates N) (a : Fin 3 → Fin N) : ℝ :=
  E (a 1) (a 2) (a 0)

def fullSymTensor (E : TensorCoordinates N) : Prop :=
  ∀ (e : Equiv.Perm (Fin 3)) (a : Fin 3 → Fin N),
    tensorEntry E (a ∘ e) = tensorEntry E a

/-- The symmetric ground-zero source space, with its inherited Frobenius norm. -/
def physicalDifferenceSpace (n : ℕ) : Submodule ℝ (TensorSpace (n+1)) where
  carrier := {E | fullSymTensor (toTensor E) ∧
    ∀ i j k, i = 0 ∨ j = 0 ∨ k = 0 → toTensor E i j k = 0}
  zero_mem' := by
    constructor
    · intro e a; rfl
    · intro i j k h; rfl
  add_mem' := by
    intro E F hE hF
    constructor
    · intro e a
      exact congrArg₂ (· + ·) (hE.1 e a) (hF.1 e a)
    · intro i j k h
      change toTensor E i j k + toTensor F i j k = 0
      rw [hE.2 i j k h, hF.2 i j k h, add_zero]
  smul_mem' := by
    intro a E hE
    constructor
    · intro e v
      exact congrArg (fun t : ℝ => a * t) (hE.1 e v)
    · intro i j k h
      change a * toTensor E i j k = 0
      rw [hE.2 i j k h, mul_zero]

/-- Modal overlap factors are part of the response and leave the norms unweighted. -/
def weightedTensor (a : Fin N → ℝ) (E : TensorCoordinates N) : TensorCoordinates N :=
  fun i j k => a i * a j * a k * E i j k

/-- The ideal second transfer, on the plane with output argument s+t. -/
def transfer (rates : Fin N → ℝ) (E : TensorCoordinates N) (s t : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k,
    E i j k / ((s + rates i) * (t + rates j) * (s + t + rates k))

def responseMap (a rates : Fin N → ℝ) (s t : ℝ) : TensorSpace N →ₗ[ℝ] ℝ where
  toFun E := transfer rates (weightedTensor a (toTensor E)) s t
  map_add' E F := by
    simp [transfer, weightedTensor, toTensor, mul_add, add_div, Finset.sum_add_distrib]
  map_smul' c E := by
    simp only [transfer, weightedTensor, toTensor, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    apply Finset.sum_congr rfl; intro k hk
    simp only [RingHom.id_apply]
    ring

def positiveGridMap (a rates : Fin N → ℝ)
    (sNodes tNodes : Fin (2*N-1) → ℝ) :
    TensorSpace N →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*N-1) × Fin (2*N-1)) where
  toFun E := WithLp.toLp 2 (fun p => responseMap a rates (sNodes p.1) (tNodes p.2) E)
  map_add' E F := by
    ext p
    exact (responseMap a rates (sNodes p.1) (tNodes p.2)).map_add E F
  map_smul' c E := by
    ext p
    exact (responseMap a rates (sNodes p.1) (tNodes p.2)).map_smul c E

def actualPositiveKernel (a rates : Fin N → ℝ) : Submodule ℝ (TensorSpace N) where
  carrier := {E | ∀ s t, 0 < s → 0 < t → responseMap a rates s t E = 0}
  zero_mem' := by intro s t hs ht; exact (responseMap a rates s t).map_zero
  add_mem' := by
    intro E F hE hF s t hs ht
    rw [map_add, hE s t hs ht, hF s t hs ht, add_zero]
  smul_mem' := by
    intro c E hE s t hs ht
    rw [map_smul, hE s t hs ht, smul_zero]

def physicalGridMap (a rates : Fin (n+1) → ℝ)
    (sNodes tNodes : Fin (2*(n+1)-1) → ℝ) :=
  (positiveGridMap a rates sNodes tNodes).comp (physicalDifferenceSpace n).subtype

def physicalH2Kernel (a rates : Fin (n+1) → ℝ) :=
  (actualPositiveKernel a rates).comap (physicalDifferenceSpace n).subtype

def sliceBundle (g : ρ → Fin N → ℝ) :
    TensorSpace N →ₗ[ℝ] EuclideanSpace ℝ (ρ × Fin N × Fin N) where
  toFun E := WithLp.toLp 2 (fun p => tensorSlice (toTensor E) (g p.1) p.2.1 p.2.2)
  map_add' := by
    intro E F
    ext p
    simp [tensorSlice, toTensor, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a E
    ext p
    simp [tensorSlice, toTensor, Finset.mul_sum, mul_left_comm]

def physicalSliceBundle (g : ρ → Fin (n+1) → ℝ) :=
  (sliceBundle g).comp (physicalDifferenceSpace n).subtype

/-- Euclidean norm of the family of source vertex signatures. -/
def signatureNorm (h : ρ → Fin (n+1) → ℝ) : ℝ :=
  Real.sqrt (∑ r, ∑ i, (h r i)^2)

/-- Literal difference between ideal H2 samples for the two frames and their own ports. -/
def sampleDifference (U V : Fin (n+1) → Fin (n+1) → ℝ)
    (b b' rates : Fin (n+1) → ℝ)
    (sNodes tNodes : Fin (2*(n+1)-1) → ℝ) :
    EuclideanSpace ℝ (Fin (2*(n+1)-1) × Fin (2*(n+1)-1)) :=
  WithLp.toLp 2 (fun p =>
    transfer rates (weightedTensor (modalOverlap V b') (cubicTensor V))
      (sNodes p.1) (tNodes p.2) -
    transfer rates (weightedTensor (modalOverlap U b) (cubicTensor U))
      (sNodes p.1) (tNodes p.2))

end C145V07.Tensor
end
end

@[expose] public section

noncomputable section

namespace C145V07.Graph

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

/-- Theorem 3, universal identification for a source of one through five vertices.
The competitor can have any finite positive size. -/
theorem smallSourceIdentification {m n : ℕ} {T : ℝ}
    (hT : 0 < T) (μ : ℝ) (hμ : 0 < μ)
    (W0 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (W1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hs0 : W0.IsSymm) (hs1 : W1.IsSymm)
    (hn0 : ∀ v u, 0 ≤ W0 v u) (hn1 : ∀ v u, 0 ≤ W1 v u)
    (hc0 : (supportGraph W0 hs0).Connected) (hc1 : (supportGraph W1 hs1).Connected)
    (b0 : State m) (b1 : State n)
    (hcyc0 : KrylovCyclic (generator μ W0) b0)
    (hcyc1 : KrylovCyclic (generator μ W1) b1)
    (hm : m ≤ 4) :
    (∃ R0 : Input T → Path m T, IsGraphResponse hT μ W0 b0 R0 ∧ ContDiffAt ℝ 2 R0 0) ∧
    (∃ R1 : Input T → Path n T, IsGraphResponse hT μ W1 b1 R1 ∧ ContDiffAt ℝ 2 R1 0) ∧
    (∀ (R0 : Input T → Path m T) (R1 : Input T → Path n T),
      IsGraphResponse hT μ W0 b0 R0 → IsGraphResponse hT μ W1 b1 R1 →
      ContDiffAt ℝ 2 R0 0 → ContDiffAt ℝ 2 R1 0 → TerminalJetsAgree hT b0 R0 b1 R1 →
      SameGraphAndPort μ W0 W1 b0 b1) := by
  sorry

/-- Theorem 8, the joint quadratic-Krylov signature criterion. The oriented
frame is genuine source spectral data and always exists. The literal joint
criterion applies in any such frame. The competitor needs only admissibility
and equality of the response jets. -/
theorem jointSignatureIdentification {m n : ℕ} {T : ℝ}
    (hT : 0 < T) (μ : ℝ) (hμ : 0 < μ)
    (W0 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (W1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hs0 : W0.IsSymm) (hs1 : W1.IsSymm)
    (hn0 : ∀ v u, 0 ≤ W0 v u) (hn1 : ∀ v u, 0 ≤ W1 v u)
    (hc0 : (supportGraph W0 hs0).Connected) (hc1 : (supportGraph W1 hs1).Connected)
    (b0 : State m) (b1 : State n)
    (hcyc0 : KrylovCyclic (generator μ W0) b0)
    (hcyc1 : KrylovCyclic (generator μ W1) b1)
    (_hN : 3 ≤ m+1)
    (ell u : ℝ) (hw : ell < u) (hband : u < 2*ell)
    (hSpectrum : NonGroundDecayBand μ W0 ell u)
    (delta : ℝ) (hd : 0 < delta)
    (hsep : ∀ j k, j ≠ k → delta^2 ≤
      signatureSq (physicalKrylov (generator μ W0) b0 ell (u-ell)) j k) :
    Nonempty (OrientedRealization μ W0 b0) ∧
    (∃ R0 : Input T → Path m T, IsGraphResponse hT μ W0 b0 R0 ∧ ContDiffAt ℝ 2 R0 0) ∧
    (∃ R1 : Input T → Path n T, IsGraphResponse hT μ W1 b1 R1 ∧ ContDiffAt ℝ 2 R1 0) ∧
    (∀ S : OrientedRealization μ W0 b0,
      Real.sqrt ((m+1:ℕ)+2) *
        jointBetaNorm (fun i : Fin m => modalOverlap S.Q b0 i.succ)
          (fun i => (S.rates i.succ-ell)/(u-ell)) (ell/(u-ell)) / delta < 1 →
      ∀ (R0 : Input T → Path m T) (R1 : Input T → Path n T),
        IsGraphResponse hT μ W0 b0 R0 → IsGraphResponse hT μ W1 b1 R1 →
        ContDiffAt ℝ 2 R0 0 → ContDiffAt ℝ 2 R1 0 → TerminalJetsAgree hT b0 R0 b1 R1 →
        SameGraphAndPort μ W0 W1 b0 b1) := by
  sorry

end C145V07.Graph
end
end

@[expose] public section

noncomputable section

namespace C145SixVertexPilot

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

/-- Identification of the explicit six-vertex source at decay one, with
its literal weights and signed port. Competitors may have any finite size
and must satisfy the stated connectedness, cyclicity and observation hypotheses. -/
theorem explicitSixVertexIdentification {n : ℕ} {T : ℝ}
    (hT : 0 < T)
    (W1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hs1 : W1.IsSymm) (hn1 : ∀ v u, 0 ≤ W1 v u)
    (hconnected1 : (supportGraph W1 hs1).Connected)
    (b1 : State n)
    (hcyclic1 : KrylovCyclic (generator 1 W1) b1)
    (R0 : Input T → Path 5 T) (R1 : Input T → Path n T)
    (hR0 : IsGraphResponse hT 1 edgeWeight port R0)
    (hR1 : IsGraphResponse hT 1 W1 b1 R1)
    (hc0 : ContinuousAt R0 0) (hc1 : ContinuousAt R1 0)
    (hData : TerminalJetsAgree hT port R0 b1 R1) :
    5 = n ∧ ∃ π : Fin 6 ≃ Fin (n+1),
      (∀ v u, generator 1 W1 (π v) (π u) = generator 1 edgeWeight v u) ∧
      (∀ v, b1 (π v) = port v) ∧
      (∀ v u, laplacian W1 (π v) (π u) = laplacian edgeWeight v u) ∧
      ((∀ v, W1 v v = 0) → ∀ v u, W1 (π v) (π u) = edgeWeight v u) := by
  sorry

end C145SixVertexPilot
end
end

@[expose] public section

noncomputable section

namespace C145V07.Tensor

open scoped BigOperators

variable {n : ℕ} {ρ : Type*} [Fintype ρ]

/-- Lemma 6, separating slices control a full physical difference with common unit.
Here delta squared is a lower bound on every distinct pair's squared signature gap. -/
theorem physical_slice_rigidity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (_hN : 2 ≤ Fintype.card ι)
    (Q : Matrix ι ι ℝ) (hQ : Q.transpose * Q = 1)
    (hunit : ∀ i, ∑ v, Q i v = 1) (h : ρ → ι → ℝ) (delta : ℝ)
    (hsep : ∀ j k, j ≠ k → delta^2 ≤ signatureSq h j k) :
    delta^2 * tensorSq (physicalDifference Q) ≤
      ((Fintype.card ι : ℝ) + 2) * sliceSq (physicalDifference Q) h := by
  sorry

/-- Lemma 9, the exact sampled and full positive-transfer kernels coincide inside V0.
Each axis has 2N-1 positive, internally distinct nodes, and the axes may overlap. -/
theorem positive_grid_kernel (_hN : 3 ≤ n+1)
    (a rates : Fin (n+1) → ℝ) (hRates : ∀ i, 0 < rates i)
    (sNodes tNodes : Fin (2*(n+1)-1) → ℝ)
    (hsNodes : Function.Injective sNodes) (htNodes : Function.Injective tNodes)
    (hsPos : ∀ i, 0 < sNodes i) (htPos : ∀ i, 0 < tNodes i) :
    LinearMap.ker (physicalGridMap a rates sNodes tNodes) = physicalH2Kernel a rates := by
  sorry

/-- Theorem 10 and its positive attained least gain inside V0. Common positive
rates, exact agreement of modal overlaps and the signed ground column are
fixed. The bound retains separation, the kernel slice estimate, and q < 1. -/
theorem fixed_calibration_stability
    (hN : 3 ≤ n+1)
    (U V : Fin (n+1) → Fin (n+1) → ℝ) (c : ℝ)
    (hU : columnOrthonormal U) (hV : columnOrthonormal V)
    (hGU : ∀ v, U v 0 = c) (hGV : ∀ v, V v 0 = c)
    (b b' rates : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < modalOverlap U b i)
    (hcalibration : modalOverlap V b' = modalOverlap U b)
    (hRates : ∀ i, 0 < rates i)
    (sNodes tNodes : Fin (2*(n+1)-1) → ℝ)
    (hsNodes : Function.Injective sNodes) (htNodes : Function.Injective tNodes)
    (hsPos : ∀ i, 0 < sNodes i) (htPos : ∀ i, 0 < tNodes i)
    (h : ρ → Fin (n+1) → ℝ) (delta beta : ℝ)
    (hd : 0 < delta) (hb : 0 ≤ beta)
    (hsep : ∀ j k, j ≠ k → delta^2 ≤ signatureSq h j k)
    (hq : Real.sqrt ((n+1:ℕ)+2)*beta/delta < 1)
    (hkernel : ∀ k : physicalDifferenceSpace n,
      k ∈ physicalH2Kernel (modalOverlap U b) rates →
      ‖physicalSliceBundle (fun r => modalOverlap U (h r)) k‖ ≤ beta*‖k‖) :
    ∃ (sigma : ℝ) (u : (physicalH2Kernel (modalOverlap U b) rates)ᗮ),
      0 < sigma ∧ ‖u‖ = 1 ∧
      ‖physicalGridMap (modalOverlap U b) rates sNodes tNodes
        (u : physicalDifferenceSpace n)‖ = sigma ∧
      (∀ v : (physicalH2Kernel (modalOverlap U b) rates)ᗮ, ‖v‖ = 1 →
        sigma ≤ ‖physicalGridMap (modalOverlap U b) rates sNodes tNodes
          (v : physicalDifferenceSpace n)‖) ∧
      (∀ r : physicalDifferenceSpace n,
        r ∈ (physicalH2Kernel (modalOverlap U b) rates)ᗮ →
        sigma*‖r‖ ≤ ‖physicalGridMap (modalOverlap U b) rates sNodes tNodes r‖) ∧
      Real.sqrt (tensorSq (cubicTensor V-cubicTensor U)) ≤
        (Real.sqrt ((n+1:ℕ)+2)*signatureNorm h /
          (delta*(1-Real.sqrt ((n+1:ℕ)+2)*beta/delta)*sigma)) *
          ‖sampleDifference U V b b' rates sNodes tNodes‖ := by
  sorry

end C145V07.Tensor
end
end
