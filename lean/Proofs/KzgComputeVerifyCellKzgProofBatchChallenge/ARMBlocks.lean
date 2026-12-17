import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDispatch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMReturnPath

set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 36000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

inductive Block where
  | entry
  | lengthA
  | lengthB
  | lengthC
  | request
  | commitBound
  | commitArgs
  | commitBad
  | commitAdvance
  | startIndex
  | indexBound
  | indexCheck
  | indexAdvance
  | indicesArgs
  | indicesBad
  | startProof
  | proofBound
  | proofArgs
  | proofBad
  | proofAdvance
  | startCell
  | cellBound
  | parseArgs
  | cellBad
  | cellAdvance
  | hashArgs
  | hashBad
  | encodeArgs
  | leave (site : ReturnSite)

namespace Block

def offset : Block → Nat
  | .entry => 0
  | .lengthA => 88
  | .lengthB => 104
  | .lengthC => 116
  | .request => 128
  | .commitBound => 192
  | .commitArgs => 200
  | .commitBad => 224
  | .commitAdvance => 228
  | .startIndex => 236
  | .indexBound => 240
  | .indexCheck => 248
  | .indexAdvance => 260
  | .indicesArgs => 268
  | .indicesBad => 280
  | .startProof => 284
  | .proofBound => 288
  | .proofArgs => 296
  | .proofBad => 312
  | .proofAdvance => 316
  | .startCell => 324
  | .cellBound => 328
  | .parseArgs => 336
  | .cellBad => 352
  | .cellAdvance => 356
  | .hashArgs => 364
  | .hashBad => 416
  | .encodeArgs => 420
  | .leave site => site.offset

def code : Block → List Arm64.Instr
  | .entry => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.enter ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.capacity
  | .lengthA => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.sizeA ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.matchA
  | .lengthB => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.sizeB ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.matchB
  | .lengthC => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.sizeC ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.matchC
  | .request => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.request
  | .commitBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.commitTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.commitExit
  | .commitArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.commitArgs
  | .commitBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.commitBad
  | .commitAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.commitNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.commitBack
  | .startIndex => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.startIndex
  | .indexBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indexTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indexExit
  | .indexCheck => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.readIndex ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indexBad
  | .indexAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indexNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indexBack
  | .indicesArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indicesArgs
  | .indicesBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.indicesBad
  | .startProof => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.startProof
  | .proofBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.proofTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.proofExit
  | .proofArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.proofArgs
  | .proofBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.proofBad
  | .proofAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.proofNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.proofBack
  | .startCell => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.startCell
  | .cellBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.cellTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.cellExit
  | .parseArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.parseArgs
  | .cellBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.cellBad
  | .cellAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.cellNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.cellBack
  | .hashArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.hashArgs
  | .hashBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.hashBad
  | .encodeArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.encodeArgs
  | .leave site => site.code

theorem checked (block : Block) : Crypto.Poly1305.ARM64.checkStraightLine wrapper block.offset block.code = true := by
  cases block with
  | entry =>
    simp only [offset,code,enter_bytes,capacity_bytes]
    decide +kernel
  | lengthA =>
    simp only [offset,code,sizeA_bytes,matchA_bytes]
    decide +kernel
  | lengthB =>
    simp only [offset,code,sizeB_bytes,matchB_bytes]
    decide +kernel
  | lengthC =>
    simp only [offset,code,sizeC_bytes,matchC_bytes]
    decide +kernel
  | request => exact fragments.requestOK
  | commitBound =>
    simp only [offset,code,commitTest_bytes,commitExit_bytes]
    decide +kernel
  | commitArgs => exact fragments.commitArgsOK
  | commitBad => exact fragments.commitBadOK
  | commitAdvance =>
    simp only [offset,code,commitNext_bytes,commitBack_bytes]
    decide +kernel
  | startIndex => exact fragments.startIndexOK
  | indexBound =>
    simp only [offset,code,indexTest_bytes,indexExit_bytes]
    decide +kernel
  | indexCheck =>
    simp only [offset,code,readIndex_bytes,indexBad_bytes]
    decide +kernel
  | indexAdvance =>
    simp only [offset,code,indexNext_bytes,indexBack_bytes]
    decide +kernel
  | indicesArgs => exact fragments.indicesArgsOK
  | indicesBad => exact fragments.indicesBadOK
  | startProof => exact fragments.startProofOK
  | proofBound =>
    simp only [offset,code,proofTest_bytes,proofExit_bytes]
    decide +kernel
  | proofArgs => exact fragments.proofArgsOK
  | proofBad => exact fragments.proofBadOK
  | proofAdvance =>
    simp only [offset,code,proofNext_bytes,proofBack_bytes]
    decide +kernel
  | startCell => exact fragments.startCellOK
  | cellBound =>
    simp only [offset,code,cellTest_bytes,cellExit_bytes]
    decide +kernel
  | parseArgs => exact fragments.parseArgsOK
  | cellBad => exact fragments.cellBadOK
  | cellAdvance =>
    simp only [offset,code,cellNext_bytes,cellBack_bytes]
    decide +kernel
  | hashArgs => exact fragments.hashArgsOK
  | hashBad => exact fragments.hashBadOK
  | encodeArgs => exact fragments.encodeArgsOK
  | leave site => exact site.checked

theorem bound (block : Block) : block.code.length ≤ 32 := by
  cases block with
  | leave site => exact Nat.le_trans site.size (by decide)
  | _ => decide +kernel

#print axioms checked
#print axioms bound
end Block
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
