module

public import CombinedModel
public import C145.C145N6OriginalGraph
public import C145.C145PaperStability
public import C145.C145PaperTheoremC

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
  refine ⟨?_, ?_, ?_⟩
  · exact C145.PaperActualResponse.exists_graph_C2_response hT μ hμ W0 hs0 hn0 hc0 b0 hcyc0
  · exact C145.PaperActualResponse.exists_graph_C2_response hT μ hμ W1 hs1 hn1 hc1 b1 hcyc1
  · intro R0 R1 hR0 hR1 hC0 hC1 hData
    obtain ⟨_, _, _, hSize, _, _, _, _, _, π, _, hGenerator, hPort, hLaplacian⟩ :=
      C145.GraphSpectralRealization.ordinary_C2_jets_determine_small_graph hT μ hμ W0 W1
        hs0 hs1 hn0 hn1 hc0 hc1 b0 b1 hcyc0 hcyc1 hm R0 R1 hR0 hR1 hC0 hC1 hData.1 hData.2
    exact ⟨hSize, π, hGenerator, hPort, hLaplacian⟩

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨S⟩ := C145.GraphSpectralRealization.connected_cyclic_graph_has_oriented_spectral_realization
      μ hμ W0 hs0 hn0 hc0 b0 hcyc0
    exact ⟨⟨S.Q, S.rates, S.c, S.orthonormal, S.ground, S.simple, S.ground_rate,
      S.higher, S.positive_overlap, S.eigenvectors, S.original_generator, S.original_laplacian⟩⟩
  · exact C145.PaperActualResponse.exists_graph_C2_response hT μ hμ W0 hs0 hn0 hc0 b0 hcyc0
  · exact C145.PaperActualResponse.exists_graph_C2_response hT μ hμ W1 hs1 hn1 hc1 b1 hcyc1
  · intro S hq R0 R1 hR0 hR1 hC0 hC1 hData
    let frame : C145.GraphSpectralRealization.OrientedRealization μ W0 b0 :=
      ⟨S.Q, S.rates, S.c, S.orthonormal, S.ground, S.simple, S.ground_rate,
        S.higher, S.positive_overlap, S.eigenvectors, S.original_generator, S.original_laplacian⟩
    have hqSq := (C145.PaperTheoremC.displayed_criterion_iff_original μ hμ W0 hs0 hn0 hc0
      b0 hcyc0 frame ell u delta hd).mp hq
    obtain ⟨_, _, _, hSize, _, _, _, _, _, π, _, hGenerator, hPort, hLaplacian⟩ :=
      C145DRE8.ordinary_C2_jets_determine_theoremC_graph hT μ hμ W0 W1
        hs0 hs1 hn0 hn1 hc0 hc1 b0 b1 hcyc0 hcyc1 ell u hw hband hSpectrum delta hd
        hsep hqSq R0 R1 hR0 hR1 hC0 hC1 hData.1 hData.2
    exact ⟨hSize, π, hGenerator, hPort, hLaplacian⟩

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
  exact C145N6Frame.literal_N6_original_graph_identification hT W1 hs1 hn1 hconnected1
    b1 hcyclic1 R0 R1 hR0 hR1 hc0 hc1 hData.1 hData.2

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
  exact C145DRE8.physical_slice_rigidity Q hQ hunit h delta hsep

/-- Lemma 9, the exact sampled and full positive-transfer kernels coincide inside V0.
Each axis has 2N-1 positive, internally distinct nodes, and the axes may overlap. -/
theorem positive_grid_kernel (_hN : 3 ≤ n+1)
    (a rates : Fin (n+1) → ℝ) (hRates : ∀ i, 0 < rates i)
    (sNodes tNodes : Fin (2*(n+1)-1) → ℝ)
    (hsNodes : Function.Injective sNodes) (htNodes : Function.Injective tNodes)
    (hsPos : ∀ i, 0 < sNodes i) (htPos : ∀ i, 0 < tNodes i) :
    LinearMap.ker (physicalGridMap a rates sNodes tNodes) = physicalH2Kernel a rates := by
  exact C145DRE8.ker_physicalGridMap a rates hRates sNodes tNodes
    hsNodes htNodes hsPos htPos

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
  exact C145DRE8.paper_fixed_calibration_stability hN U V c hU hV hGU hGV
    b b' rates ha hcalibration hRates sNodes tNodes hsNodes htNodes hsPos htPos
    h delta beta hd hb hsep hq hkernel

end C145V07.Tensor
end
end
