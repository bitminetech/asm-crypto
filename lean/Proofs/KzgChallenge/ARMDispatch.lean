import Proofs.KzgChallenge.ARMRealEntry
import Proofs.KzgChallenge.ARMHardwareBudget

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (ShaCallResult)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path view_scoped restrict_byte_read restrict_byte_write)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.Kzg.FrFromDigest (digestAt)

structure ProfileABI (i : Image) (s out : State) : Prop where
  nonvolatile : Crypto.ARM64.Imported.nonvolatile out = Crypto.ARM64.Imported.nonvolatile s
  stack : out.sp = s.sp
  vectors : PreservedVectors s out
  scalar : i.fast = false → out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  threadPointer : out.tpidrEl0 = s.tpidrEl0

theorem vector_registers {s out : State} (eq : out.vregs = s.vregs) : PreservedVectors s out := by
  intro r _ _
  simp only [Arm64.State.readVReg128, eq]

variable {i : Image} {base : Word} {c : Invocation i base} {blobOut out : State}
  {head events : List InstructionObservation}

inductive HashRun (c : Invocation i base) (blobOut : State) (head : List InstructionObservation) :
    State → List InstructionObservation → Prop where
  | scalar {out trace} (slow : i.fast = false)
      (path : LinkedExecution (text i base) (hashEntry i base blobOut) trace out)
      (result : ShaCallResult (address i base .hash) (hashEntry i base blobOut) out
        (message c.blob c.commitment) trace) : HashRun c blobOut head out trace
  | sha {entry final trace} (fast : i.fast = true)
      (initial : LinkedExecution (text i base) c.original head entry)
      (untouched : ∀ p, ¬(scope i base c.cpu).exclusive p → entry.mem.cells p = c.original.mem.cells p)
      (projected : hashEntry i base blobOut = view (scope i base c.cpu) entry)
      (resources : Accelerated.Resources (scope i base c.cpu) (address i base .hash)
        c.cpu.sp (scratchData c.cpu) entry c.blob c.commitment)
      (ran : Accelerated.Returned (scope i base c.cpu) (address i base .hash)
        c.cpu.sp (scratchData c.cpu) entry final c.blob c.commitment trace) :
      HashRun c blobOut head (view (scope i base c.cpu) final) (trace.map Crypto.ARM64.SHA.Event.observation)

structure HashResult (c : Invocation i base) (s out : State) : Prop where
  abi : ProfileABI i s out
  returnAddress : out.pc = s.readReg64 .lr
  running : out.status = .Running
  frame : ∀ p, ¬(Accelerated.nested c.cpu.sp).Contains p → ¬(hashOutput (scratchData c.cpu)).Contains p →
    out.mem.cells p = s.mem.cells p
  readable : ∀ p, (scope i base c.cpu).protected p → out.mem.canRead p 1 = true
  write : ∀ p, (scope i base c.cpu).exclusive p → out.mem.canWrite p 1 = true
  rights : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope i base c.cpu) out.mem

theorem HashRun.result (run : HashRun c blobOut head out events)
    (copy : BlobCopyPrefix (blobStart c.cpu) blobOut 8192 8192)
    (init : LinkedExecution (text i base) c.cpu head (hashEntry i base blobOut)) :
    HashResult c (hashEntry i base blobOut) out := by
  cases run with
  | scalar slow path ret =>
    have all := init.append path
    have abi := ret.abi
    refine ⟨⟨abi.nonvolatile, abi.stack, vector_registers abi.vectors, fun _ => abi.vectors,
      abi.fpsr, abi.threadPointer⟩, ret.returnAddress, ret.running, ?_,
      fun p held => linked_readable all p 1 (c.readable p held), ?_,
      c.authority.transport (fun p => all.keeps_permissions p)⟩
    · intro p noStack noDst
      obtain ⟨extent, entry⟩ := ret.caller
      apply ret.frame
      · apply caller_outside_delta _ entry.stackValid
        rw [child_stack c blobOut copy]
        exact noStack
      · apply caller_outside_delta _ entry.outputValid
        rw [child_output c blobOut copy]
        exact noDst
    · intro p held
      have granted := c.write p held
      simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at granted ⊢
      exact (all.keeps_permissions p) ▸ granted
  | sha fast actual _ projected resources ran =>
    rw [projected]
    have r := ran.hash.result
    refine ⟨⟨r.saved, r.stack, r.vectors, by simp [fast], r.fpStatus, r.threadPointer⟩,
      r.pc, r.live, ?_, ?_, ?_, view_scoped _ _⟩
    · intro p noStack noDst
      exact congrArg (Option.map fun (perm, byte) =>
        (Crypto.BlsFp6Mul.RISCV64.restrictPerm (scope i base c.cpu) p perm, byte)) (ran.frame p noStack noDst)
    · exact fun p held => restrict_byte_read held
        ((Accelerated.grants ran.hash.observed p).2 (resources.readable p held))
    · intro p held
      apply restrict_byte_write held
      have granted := resources.writable p held
      simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at granted ⊢
      exact (Accelerated.grants ran.hash.observed p).1 ▸ granted

theorem dispatch (c : Invocation i base) (blobOut : State)
    (progress : BlobCopyPrefix (blobStart c.cpu) blobOut 8192 8192)
    (init : LinkedExecution (text i base) c.cpu head (hashEntry i base blobOut)) :
    ∃ out trace, HashRun c blobOut head out trace ∧
      digestAt out.mem (scratchData c.cpu + 131200#64) = (Crypto.Reference.sha256 (message c.blob c.commitment)).2 := by
  cases fast : i.fast with
  | false =>
    have resources := hash_entry_ready fast c blobOut progress (init.keeps_code (c.load .hash))
    have live := (hash_entry_regs c blobOut progress).2.2.2.2.2.2
    obtain ⟨out, body, verified, result, digest⟩ :=
      execute_hash i base fast (hashEntry i base blobOut) c.blob c.commitment rfl live resources.1 resources.2
    rw [(hash_entry_regs c blobOut progress).2.1] at digest
    exact ⟨out, body, .scalar fast verified result, digest⟩
  | true =>
    obtain ⟨entry, entered, projected, untouched⟩ := restore_linked_path init c.original c.projected
    have resources := hash_real_entry fast progress entered projected
    obtain ⟨final, trace, ran⟩ := Accelerated.invoke resources
    refine ⟨_, _, .sha fast entered untouched projected resources ran, ?_⟩
    exact (real_digest _ _ _).trans ran.digest

#print axioms dispatch

end Crypto.Kzg.Challenge.ARM64
