import Proofs.KzgVerifyKzgProof.RISCVScalarSpace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec)
open Crypto.Kzg.FrFromBytes.RISCV64 (multiplyBase imageRegion stackRegion radixRegion inputRegion
  outputRegion constantRegion Result finished rejection)

structure Site (base : Addr) (cpu : CPU) : Prop where
  image : ∀ i : Crypto.Kzg.FrFromBytes.RISCV64.Image, Crypto.Poly1305.RISCV64.loaded i.bytes (Crypto.Kzg.FrFromBytes.RISCV64.Image.address base i) cpu
  imageValid : ∀ i : Crypto.Kzg.FrFromBytes.RISCV64.Image, (imageRegion base i).Valid
  executable : ∀ i : Crypto.Kzg.FrFromBytes.RISCV64.Image, cpu.mem.canExec (Crypto.Kzg.FrFromBytes.RISCV64.Image.address base i) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  radixValid : (radixRegion base).Valid
  constantValid : (constantRegion base).Valid
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  scopeSeparated : ∀ p, (Crypto.Kzg.FrFromBytes.RISCV64.scope base cpu).shared p → ¬(Crypto.Kzg.FrFromBytes.RISCV64.scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radix : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages


open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


def scalarCall (p : Entry l v base a) (h : Launched l v base a s c)
    (q : c.scalar) (g : Scalar.Site (base + BitVec.ofInt 64 (delta c)) s) :
    Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s := by
  have worker := p.inputs.valid.worker h.step.room
  have separate := h.scalar_separated p q
  exact {
    pc := h.pc
    image := g.image
    imageValid := g.imageValid
    executable := g.executable
    codeAlign := g.codeAlign
    multiplyAlign := g.multiplyAlign
    stackAlign := g.stackAlign
    returnAlign := g.returnAlign
    radixAlign := g.radixAlign
    outputAlign := by rw [h.scalar_output q,VerifyImpl.Layout.at_slot];exact worker.aligned _
    constantAlign := g.constantAlign
    stackRoom := by rw [h.sp];exact Nat.le_trans (by change 224 ≤ 4064;decide) (Stack.available p.inputs.room)
    stackValid := (h.scalar_bounds p).1
    inputValid := by rw [h.scalar_input q];exact p.inputs.valid.input _
    radixValid := g.radixValid
    outputValid := by rw [h.scalar_output q];exact worker.slot _
    constantValid := g.constantValid
    stackInput := separate.1
    outputInput := separate.2.1
    stackRadix := g.stackRadix
    stackOutput := separate.2.2
    scopeSeparated := g.scopeSeparated
    readInput := g.readInput
    readRadix := g.readRadix
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    radix := g.radix
    constants := g.constants
    inverse := g.inverse
  }

#print axioms scalarCall

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
