import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Dispatch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ReturnPath

set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 36000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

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
  | .lengthA => 74
  | .lengthB => 94
  | .lengthC => 104
  | .request => 114
  | .commitBound => 202
  | .commitArgs => 213
  | .commitBad => 237
  | .commitAdvance => 246
  | .startIndex => 254
  | .indexBound => 256
  | .indexCheck => 263
  | .indexAdvance => 278
  | .indicesArgs => 284
  | .indicesBad => 297
  | .startProof => 306
  | .proofBound => 315
  | .proofArgs => 327
  | .proofBad => 343
  | .proofAdvance => 352
  | .startCell => 360
  | .cellBound => 369
  | .parseArgs => 381
  | .cellBad => 410
  | .cellAdvance => 415
  | .hashArgs => 423
  | .hashBad => 466
  | .encodeArgs => 471
  | .leave site => site.offset

def code : Block → List X86.Instr
  | .entry => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.enter ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.capacity
  | .lengthA => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.sizeA ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.matchA
  | .lengthB => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.sizeB ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.matchB
  | .lengthC => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.sizeC ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.matchC
  | .request => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.request
  | .commitBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.commitTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.commitExit
  | .commitArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.commitArgs
  | .commitBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.commitBad
  | .commitAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.commitNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.commitBack
  | .startIndex => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.startIndex
  | .indexBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indexTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indexExit
  | .indexCheck => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.readIndex ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indexBad
  | .indexAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indexNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indexBack
  | .indicesArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indicesArgs
  | .indicesBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.indicesBad
  | .startProof => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.startProof
  | .proofBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.proofTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.proofExit
  | .proofArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.proofArgs
  | .proofBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.proofBad
  | .proofAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.proofNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.proofBack
  | .startCell => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.startCell
  | .cellBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.cellTest ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.cellExit
  | .parseArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.parseArgs
  | .cellBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.cellBad
  | .cellAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.cellNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.cellBack
  | .hashArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.hashArgs
  | .hashBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.hashBad
  | .encodeArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.encodeArgs
  | .leave site => site.code

theorem checked (block : Block) : checkFragment block.offset block.code = true := by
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
