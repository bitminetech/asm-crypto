import Proofs.KzgVerifyKzgProof.ARMScalarSpace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Scalar

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8 restricted_read64)
open Arm64 (State)

open Crypto.Kzg.FrFromBytes.ARM64

structure Site (base : Crypto.Baseline.Address) (cpu : State) : Prop where
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  radixAligned : (radixRegion base).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  radixValid : (radixRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radixMatch : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

end Crypto.Kzg.VerifyKzgProof.ARM64.Scalar

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages


open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


def scalarCall (p : Entry l v base a) (h : Launched l v base fast a s c)
    (q : c.scalar) (g : Scalar.Site (base + BitVec.ofInt 64 (delta c)) s) :
    Crypto.Kzg.BlobToPoly.ARM64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s := by
  have worker := p.inputs.valid.worker h.step.room
  have separate := h.scalar_separated p q
  exact {
    live := h.live
    pc := h.pc
    image := g.image
    multiplyImage := g.multiplyImage
    stackAligned := g.stackAligned
    savedAligned := g.savedAligned
    localAligned := g.localAligned
    returnAligned := g.returnAligned
    radixAligned := g.radixAligned
    outputAligned := by rw [h.scalar_output q,VerifyImpl.Layout.at_slot];exact worker.aligned _
    constantAligned := g.constantAligned
    codeValid := g.codeValid
    stackValid := (h.scalar_bounds p).1
    inputValid := by rw [h.scalar_input q];exact p.inputs.valid.input _
    radixValid := g.radixValid
    outputValid := by rw [h.scalar_output q];exact worker.slot _
    multiplyValid := g.multiplyValid
    constantsValid := g.constantsValid
    stackInput := separate.1
    outputInput := separate.2.1
    stackRadix := g.stackRadix
    stackOutput := separate.2.2
    stackCode := g.stackCode
    stackMultiply := g.stackMultiply
    stackConstants := g.stackConstants
    outputCode := g.outputCode
    outputMultiply := g.outputMultiply
    outputConstants := g.outputConstants
    outputRadix := g.outputRadix
    readInput := g.readInput
    readRadix := g.readRadix
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    radixMatch := g.radixMatch
    constantsMatch := g.constantsMatch
    inverseMatch := g.inverseMatch
  }

#print axioms scalarCall

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
