import Proofs.KzgVerifyBlobKzgProof.ARMEvalSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.ARM64

open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.BatchInverse (words residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)

noncomputable def blobContext (base : Address) (cpu : State) : Context :=
  ⟨restrictedCPU (scopeAt base cpu) cpu⟩

structure BlobInstall (c : Context) (s : State) : Prop where
  tables : BatchInverse.ARM64.Inversion.Constants c.frame c.inv s
  apart : Inversion.Separate c.req c.inv
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded s.mem
  read : ∀ p, available c.req c.frame p → s.mem.canRead p 1 = true
  write : ∀ p, c.frame.area.Contains p ∨ c.req.writable p → s.mem.canWrite p 1 = true
  size : Literal c.req c.frame c.count
  countValue : (view s).read64 c.count = 4096#64
  addition : Fixed c (addRegion c)
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → s.mem.canRead p 1 = true
  childCode : (BatchInverse.ARM64.wrapper c.child).CodeLoaded s.mem
  addCode : (FrAdd.ARM64.program c.add).CodeLoaded s.mem
  subCode : (FrSub.ARM64.program c.sub).CodeLoaded s.mem
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)

theorem BlobInstall.ready {c : Context} (h : BlobInstall c c.entry) (a : Layout c.req c.frame) :
    Ready c c.entry := ⟨a,h.tables,h.apart,h.aligned,h.code,h.read,h.write,h.size,h.countValue,h.addition,h.subtraction,h.countRead,h.childCode,h.addCode,h.subCode⟩

theorem BlobInstall.inputs {c : Context} (h : BlobInstall c c.entry)
    (a : c.req.Canonical (view c.entry)) : Inputs c := ⟨a,h.mulCode⟩

theorem blob_canonical {base : Address} {cpu : State} (r : Request)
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

structure BlobEvalSite (base : Address) (cpu : State) : Prop where
  install : BlobInstall (blobContext base cpu) (blobContext base cpu).entry
  disjoint : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  domain : DomainImage (blobContext base cpu)

#print axioms BlobInstall.ready
#print axioms BlobInstall.inputs
#print axioms blob_canonical

end Crypto.Kzg.Evaluate.ARM64
