import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDispatch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVReturnPath

set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 36000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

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
  | .lengthA => 72
  | .lengthB => 82
  | .lengthC => 90
  | .request => 98
  | .commitBound => 166
  | .commitArgs => 170
  | .commitBad => 206
  | .commitAdvance => 210
  | .startIndex => 214
  | .indexBound => 216
  | .indexCheck => 220
  | .indexAdvance => 234
  | .indicesArgs => 238
  | .indicesBad => 248
  | .startProof => 250
  | .proofBound => 252
  | .proofArgs => 256
  | .proofBad => 274
  | .proofAdvance => 278
  | .startCell => 282
  | .cellBound => 284
  | .parseArgs => 288
  | .cellBad => 310
  | .cellAdvance => 312
  | .hashArgs => 316
  | .hashBad => 378
  | .encodeArgs => 380
  | .leave site => site.offset

def code : Block → List Crypto.X25519.Invert.RISCV64.Op
  | .entry => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.enter ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.capacity
  | .lengthA => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.sizeA ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.matchA
  | .lengthB => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.sizeB ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.matchB
  | .lengthC => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.sizeC ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.matchC
  | .request => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.request
  | .commitBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.commitExit
  | .commitArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.commitArgs
  | .commitBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.commitBad
  | .commitAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.commitNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.commitBack
  | .startIndex => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.startIndex
  | .indexBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.indexExit
  | .indexCheck => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.readIndex ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.indexBad
  | .indexAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.indexNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.indexBack
  | .indicesArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.indicesArgs
  | .indicesBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.indicesBad
  | .startProof => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.startProof
  | .proofBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.proofExit
  | .proofArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.proofArgs
  | .proofBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.proofBad
  | .proofAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.proofNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.proofBack
  | .startCell => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.startCell
  | .cellBound => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.cellExit
  | .parseArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.parseArgs
  | .cellBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.cellBad
  | .cellAdvance => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.cellNext ++ Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.cellBack
  | .hashArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.hashArgs
  | .hashBad => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.hashBad
  | .encodeArgs => Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.encodeArgs
  | .leave site => site.code

theorem checked (block : Block) : Crypto.RISCV64.Linked.checkFragment referenceImages () block.offset block.code = true := by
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
  | commitBound => exact fragments.commitExitOK
  | commitArgs => exact fragments.commitArgsOK
  | commitBad => exact fragments.commitBadOK
  | commitAdvance =>
    simp only [offset,code,commitNext_bytes,commitBack_bytes]
    decide +kernel
  | startIndex => exact fragments.startIndexOK
  | indexBound => exact fragments.indexExitOK
  | indexCheck =>
    simp only [offset,code,readIndex_bytes,indexBad_bytes]
    decide +kernel
  | indexAdvance =>
    simp only [offset,code,indexNext_bytes,indexBack_bytes]
    decide +kernel
  | indicesArgs => exact fragments.indicesArgsOK
  | indicesBad => exact fragments.indicesBadOK
  | startProof => exact fragments.startProofOK
  | proofBound => exact fragments.proofExitOK
  | proofArgs => exact fragments.proofArgsOK
  | proofBad => exact fragments.proofBadOK
  | proofAdvance =>
    simp only [offset,code,proofNext_bytes,proofBack_bytes]
    decide +kernel
  | startCell => exact fragments.startCellOK
  | cellBound => exact fragments.cellExitOK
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
