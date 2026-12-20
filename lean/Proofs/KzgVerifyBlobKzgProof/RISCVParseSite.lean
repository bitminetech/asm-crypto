import Proofs.KzgComputeCells.RISCVDecodePair
import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgVerifyBlobKzgProof.Values

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data)

structure BlobVerifierSite (base : Addr) (cpu : CPU) : Prop where
  count : countWord cpu = BitVec.ofNat 64 4096
  countAlign : (countArea cpu).base.toNat % 8 = 0
  countValid : (countArea cpu).Valid
  countRead : ∀ p, (countArea cpu).Contains p → cpu.mem.canRead p 1 = true
  images : ∀ i : Image, loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Image, (imageArea base i).Valid
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (imageArea base i).bytes = true
  codeAlign : ∀ i : Image, (i.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  poolAlign : (poolArea base).base.toNat % 8 = 0
  radixAlign : (radixArea base).base.toNat % 8 = 0
  poolValid : (poolArea base).Valid
  radixValid : (radixArea base).Valid
  separated : ∀ p, (scope base cpu 4096).shared p → ¬(scope base cpu 4096).exclusive p
  stackRead : ∀ p, (stackArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu 4096).Contains p → cpu.mem.canWrite p 1 = true
  inputRead : ∀ p, (inputArea cpu 4096).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  radixRead : ∀ p, (radixArea base).Contains p → cpu.mem.canRead p 1 = true
  radix : (readLimbs cpu.mem (radixArea base).base).value = radixSquared
  constants : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverse : cpu.mem.read64 ((poolArea base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

variable {base : Addr} {cpu : CPU} {l : Layout} {v : Input} {k : Stack}

theorem blob_input (arg : cpu.reg 10#5 = l.blob) : inputArea cpu 4096 = l.source .blob := by
  unfold inputArea
  rw [arg]
  rfl

theorem blob_output (arg : cpu.reg 12#5 = l.poly.base) : outputArea cpu 4096 = l.poly := by
  unfold outputArea
  rw [arg]
  rfl

def BlobVerifierSite.call (site : BlobVerifierSite base cpu)
    (s : Space l v k) (w : Workspace l v) (pc : cpu.pc = base)
    (sp : cpu.reg 2#5 = k.child) (fit : 336 ≤ k.depth)
    (arg : cpu.reg 10#5 = l.blob) (dest : cpu.reg 12#5 = l.poly.base) : Invocation base := by
  have inside : Within (stackArea cpu) k.full := by
    unfold stackArea
    rw [sp]
    exact Stack.child_in s.room fit
  have stackOut : (stackArea cpu).Disjoint (outputArea cpu 4096) := by
    rw [blob_output dest]
    exact fun p x => s.scratch p ⟨inside p x.1,w.poly_in p x.2⟩
  have target := blob_output dest
  have input := blob_input arg
  exact {
    cpu := cpu
    n := 4096
    pc := pc
    count := site.count
    countAlign := site.countAlign
    countValid := site.countValid
    countRead := site.countRead
    images := site.images
    imageValid := site.imageValid
    executable := site.executable
    codeAlign := site.codeAlign
    stackAlign := site.stackAlign
    returnAlign := site.returnAlign
    outputAlign := by rw [dest];exact w.aligned.2.1
    poolAlign := site.poolAlign
    radixAlign := site.radixAlign
    stackRoom := by rw [sp];exact fit.trans (Stack.available s.room)
    outputValid := by rw [target];exact w.poly
    inputValid := by rw [input];exact s.valid.input .blob
    poolValid := site.poolValid
    radixValid := site.radixValid
    stackOutput := stackOut
    separated := site.separated
    stackRead := site.stackRead
    stackWrite := site.stackWrite
    outputWrite := site.outputWrite
    inputRead := site.inputRead
    poolRead := site.poolRead
    radixRead := site.radixRead
    radix := site.radix
    constants := site.constants
    inverse := site.inverse
  }

theorem BlobVerifierSite.input (site : BlobVerifierSite base cpu)
    (s : Space l v k) (w : Workspace l v) (pc : cpu.pc = base)
    (sp : cpu.reg 2#5 = k.child) (fit : 336 ≤ k.depth)
    (arg : cpu.reg 10#5 = l.blob) (dest : cpu.reg 12#5 = l.poly.base)
    (data : Data l v cpu.mem) :
    inputs (site.call s w pc sp fit arg dest) = ComputeCells.fields v.blob := by
  change ComputeCells.fields (inputVector (n := 4096) cpu.mem (cpu.reg 10#5)) = _
  rw [arg]
  exact congrArg ComputeCells.fields data.blob

#print axioms blob_input
#print axioms blob_output
#print axioms BlobVerifierSite.input

end Crypto.Kzg.BlobToPoly.RISCV64
