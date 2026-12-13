import Proofs.BlsPsi2.RISCVPlatform
import Proofs.BlsPsi2.RISCVNormalizedValue

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

abbrev AffineNative := @Crypto.BlsG2Affine.RISCV64.Native
abbrev AffineResult := @Crypto.BlsG2Affine.RISCV64.SerialResult

def negInput (scaled : CPU) := negateCPU (selectedCPU false scaled)
def negOutput (scaled : CPU) := Crypto.BlsFp2NegStandard.RISCV64.execute (negInput scaled)
def normalizedInput (scaled : CPU) := selectedCPU true (negOutput scaled)

noncomputable def scaleEvents (affine : CPU) :=
  Crypto.BlsFp2MulFpStandard.RISCV64.trace (scaleView (scaleCPU affine))

def negEvents (scaled : CPU) :=
  Crypto.BlsFp2NegStandard.RISCV64.observation (negInput scaled)

def finalCPU (scaled : CPU) := runDecoded leave (normalizedCPU (normalizedInput scaled))

noncomputable def fullTrace (initial affine scaled : CPU) (affineEvents : List (List Access)) :=
  affineTrace initial ++ affineEvents ++ (scaleTrace affine ++ scaleEvents affine) ++
    (selectedTrace false scaled ++ negateTrace (selectedCPU false scaled) ++ negEvents scaled) ++
    (selectedTrace true (negOutput scaled) ++ normalizationTrace (normalizedInput scaled) ++
      observations leave (normalizedCPU (normalizedInput scaled)))

structure Outer {base : Addr} (c : Invocation base) (affine scaled : CPU) : Prop where
  scalePrep : Replay riscvInstructions base affine (scaleTrace affine) (scaleCPU affine)
  scaleEntry : ScaleEntry c affine (scaleCPU affine)
  scale : ScaleResult c (scaleCPU affine) scaled (scaleEvents affine)
  chooseX : BeforeSelect c false scaled
  selectX : Replay riscvInstructions base scaled (selectedTrace false scaled) (selectedCPU false scaled)
  negPrep : Replay riscvInstructions base (selectedCPU false scaled) (negateTrace (selectedCPU false scaled))
    (negInput scaled)
  negEntry : NegEntry c (selectedCPU false scaled) (negInput scaled)
  neg : NegResult c (negInput scaled) (negOutput scaled) (negEvents scaled)
  chooseY : BeforeSelect c true (negOutput scaled)
  selectY : Replay riscvInstructions base (negOutput scaled) (selectedTrace true (negOutput scaled))
    (normalizedInput scaled)
  beforeNormal : BeforeNormal c (normalizedInput scaled)
  normal : Replay riscvInstructions base (normalizedInput scaled) (normalizationTrace (normalizedInput scaled))
    (normalizedCPU (normalizedInput scaled))
  normalTail : NormalTail c (normalizedInput scaled) (normalizedCPU (normalizedInput scaled))
  finish : Replay riscvInstructions base (normalizedCPU (normalizedInput scaled))
    (observations leave (normalizedCPU (normalizedInput scaled))) (finalCPU scaled)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outer {base : Addr} {c : Invocation base} {affine : CPU} {events}
    (path : AffineNative (affineCall c) (affineCPU c.cpu) events affine)
    (result : AffineResult (affineCall c) affine) : ∃ scaled, Outer c affine scaled := by
  obtain ⟨scalePrep,scaleEntry⟩ := scale_setup path result
  obtain ⟨scaled,scaledResult⟩ := scale_after_affine path result
  have chooseX := x_select_ready scaleEntry scaledResult
  have selectX := (select_stage chooseX).1
  obtain ⟨negPrep,negEntry⟩ := neg_setup chooseX
  have neg := neg_run negEntry (neg_source_value result scaleEntry scaledResult)
  have chooseY := y_select_ready negEntry neg
  have selectY := (select_stage chooseY).1
  have normEntry := normal_ready chooseY
  obtain ⟨norm,normTail⟩ := normalization normEntry
  refine ⟨scaled,⟨scalePrep,scaleEntry,scaledResult,chooseX,selectX,negPrep,negEntry,neg,chooseY,selectY,
    normEntry,norm,normTail,?_⟩⟩
  exact leave_replay (normEntry.ctx.advance norm) normTail.pc normTail.stack

end Crypto.BlsPsi2.RISCV64
