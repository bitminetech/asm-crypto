import Proofs.KzgVerifyBlobKzgProof.RISCVEvalSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

open Crypto.Kzg.BatchInverse (words residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view_mem view_register)

noncomputable def blobContext (_base : Address) (cpu : CPU) : Context :=
  ⟨restrictedCPU (sc cpu) cpu⟩

structure BlobInstall (c : Context) (s : CPU) : Prop where
  tables : BatchInverse.RISCV64.Inversion.Constants c.frame c.inv s
  apart : Inversion.Separate c.req c.inv
  code : Loaded (images c.base) s.mem
  exec : CodeGrants Image.riscvInstructions c.base s
  invExec : CodeGrants Crypto.Kzg.FrInverse.Qualified.riscvPrefix c.inv s
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → s.mem.canWrite p 1 = true
  suffix : ∀ i : Fin 2, s.mem.read8 (BatchInverse.RISCV64.Multiply.address c.inv + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  size : Literal c.req c.frame c.count
  countValue : (view s).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → s.mem.canRead p 1 = true
  addExec : s.mem.canExec c.add (addRegion c).bytes = true
  addSuffix : ∀ i : Fin 2, s.mem.read8 (c.add + BitVec.ofNat 64 (byteLength FrAdd.riscvInstructions + i.val)) =
    FrAdd.riscvFetchSuffix[i.val]!.toBitVec
  subExec : s.mem.canExec c.sub (subRegion c).bytes = true
  subSuffix : ∀ i : Fin 2, s.mem.read8 (c.sub + BitVec.ofNat 64 (byteLength FrSub.riscvInstructions + i.val)) =
    FrSub.riscvFetchSuffix[i.val]!.toBitVec
  batchExec : CodeGrants BatchInverse.Image.riscvInstructions c.child s


theorem BlobInstall.ready {c : Context} (h : BlobInstall c c.entry) (a : Layout c.req c.frame) :
    Ready c c.entry := ⟨a,h.tables,h.apart,h.code,h.exec,h.invExec,h.read,h.write,h.suffix,h.size,h.countValue,h.addition,h.subtraction,h.countRead,h.addExec,h.addSuffix,h.subExec,h.subSuffix,h.batchExec⟩

theorem blob_inputs {c : Context}
    (a : c.req.Canonical (view c.entry)) : Inputs c := ⟨a⟩

theorem blob_canonical {base : Address} {cpu : CPU} (r : Request)
    (h : r.Canonical cpu.mem) : r.Canonical (blobContext base cpu).entry.mem := by
  have all (j n : Nat) : words r.input (blobContext base cpu).entry.mem j n =
      words r.input cpu.mem j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [words,words,ih]
      simp only [residue,readLimbs,blobContext,restrictedCPU,view_mem,restricted_read64]
  constructor
  · simpa only [residue,readLimbs,blobContext,restrictedCPU,view_mem,restricted_read64] using h.z
  · rw [Request.inputs,all]
    exact h.poly

structure BlobEvalSite (base : Address) (cpu : CPU) (machine : Machine) : Prop where
  install : BlobInstall (blobContext base cpu) (blobContext base cpu).entry
  link : Link (blobContext base cpu)
  separate : ∀ p, (sc cpu).exclusive p → ¬(sc cpu).shared p
  code : Loaded (images cpu.pc) cpu.mem
  place : ∀ r : Piece, ChunkCodePlacement ((images cpu.pc).bytes r) ((images cpu.pc).address r) cpu.mem
  ram : ∀ p, (sc cpu).protected p → RAMWindow p 1
  board : ScalarBoard machine
  state : StateAgrees machine cpu
  image : DomainImage ⟨cpu⟩
  domainPlace : ChunkCodePlacement Domain.Qualified.riscvInstructions (Context.mk cpu).domain cpu.mem
  reversalPlace : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions
    (Domain.Qualified.RISCV64.reversalBase (Context.mk cpu).domain) cpu.mem
  rootsPlace : ∀ r : RootsOfUnity.Qualified.RISCV64.Routine,
    ChunkCodePlacement r.bytes (r.address (Domain.Qualified.RISCV64.rootsBase (Context.mk cpu).domain)) cpu.mem

#print axioms BlobInstall.ready
#print axioms blob_inputs
#print axioms blob_canonical

end Crypto.Kzg.Evaluate.RISCV64
