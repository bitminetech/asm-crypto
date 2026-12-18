import Proofs.BlsXmd.ARMFastResources
import Proofs.BlsXmd.ARMScalarLink
import Proofs.KzgChallenge.ARMGrants
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 580000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.HMACSHA256.ARM64 (ShaCallResult ScopedPermissions)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restrict_byte_read restrict_byte_write view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8 restricted_read restricted_write)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

structure ProfileABI (fast : Bool) (s out : CPU) : Prop where
  nonvolatile : Crypto.ARM64.Imported.nonvolatile out = Crypto.ARM64.Imported.nonvolatile s
  stack : out.sp = s.sp
  vectors : PreservedVectors s out
  scalar : fast = false → out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  threadPointer : out.tpidrEl0 = s.tpidrEl0

theorem vector_registers {s out : CPU} (eq : out.vregs = s.vregs) : PreservedVectors s out := by
  intro r _ _
  simp only [Arm64.State.readVReg128, eq]

private theorem real_read {sc : BorrowScope} {m : Arm64.Memory} {p : Address} (hit : sc.protected p)
    (granted : (restrictMem sc m).canRead p 1 = true) : m.canRead p 1 = true := by
  have reach (i : Nat) (h : i < 1) : sc.protected (p + BitVec.ofNat 64 i) := by
    have eq : i = 0 := by omega
    simpa only [eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  exact (restricted_read reach).symm.trans granted

private theorem real_write {sc : BorrowScope} {m : Arm64.Memory} {p : Address} (hit : sc.exclusive p)
    (granted : (restrictMem sc m).canWrite p 1 = true) : m.canWrite p 1 = true := by
  have reach (i : Nat) (h : i < 1) : sc.exclusive (p + BitVec.ofNat 64 i) := by
    have eq : i = 0 := by omega
    simpa only [eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  exact (restricted_write reach).symm.trans granted


variable {sc : BorrowScope} {base : Address} {a : ByteArray} {s out : CPU} {fast : Bool}

theorem HashReady.real (r : HashReady sc fast base (view sc s) a)
    (loaded : (hashCode fast base).CodeLoaded s.mem) : HashReady sc fast base s a := by
  refine ⟨r.pc,r.live,loaded,r.length,?_,r.msgAligned,r.outAligned,r.aligned,r.available,
    r.input,r.output,r.stack,r.code,r.oi,r.os,r.oc,r.si,r.st,r.textHeld,r.inHeld,r.outHeld,
    r.stackHeld,fun p h => real_read h (r.read p h),fun p h => real_write h (r.write p h)⟩
  have enc := r.encoded
  exact ⟨(restricted_read64 _ _ _).symm.trans enc.size,
    (restricted_read64 _ _ _).symm.trans enc.offset,
    (restricted_read64 _ _ _).symm.trans enc.count,
    fun j => (restricted_read8 _ _ _).symm.trans (enc.bytes j)⟩

structure HashPost (sc : BorrowScope) (fast : Bool) (s out : CPU) (a : ByteArray) : Prop where
  abi : ProfileABI fast s out
  pc : out.pc = s.readReg64 .lr
  live : out.status = .Running
  digest : Holds out.mem (s.readReg64 .x1) (sha a)
  frame : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p →
    out.mem.cells p = s.mem.cells p
  read : ∀ p, sc.protected p → out.mem.canRead p 1 = true
  write : ∀ p, sc.exclusive p → out.mem.canWrite p 1 = true
  rights : ScopedPermissions sc out.mem

theorem scalar_post {α : Type} {text : α → Program} {events : List InstructionObservation}
    (ready : HashReady sc false base s a) (rights : ScopedPermissions sc s.mem)
    (path : LinkedExecution text s events out) (call : ShaCallResult base s out (packet a) events) :
    HashPost sc false s out a := by
  have abi := call.abi
  refine ⟨⟨abi.nonvolatile,abi.stack,vector_registers abi.vectors,fun _ => abi.vectors,
    abi.fpsr,abi.threadPointer⟩,call.returnAddress,call.running,scalar_digest call ready.length,?_,
    fun p h => linked_readable path p 1 (ready.read p h),?_,rights.transport path.keeps_permissions⟩
  · intro p stack digest
    exact call.frame p (caller_outside_delta _ ready.stack p stack)
      (caller_outside_delta _ ready.output p digest)
  · intro p h
    have w := ready.write p h
    simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Bool.and_true] at w ⊢
    exact (path.keeps_permissions p) ▸ w

theorem fast_post {events : List Crypto.ARM64.SHA.Event}
    (ready : HashReady sc true base s a)
    (ran : Accelerated.Hash base s out a (Accelerated.authority sc base) events) :
    HashPost sc true (view sc s) (view sc out) a := by
  have r := ran.result
  have perm := Crypto.Kzg.Challenge.ARM64.Accelerated.grants ran.observed
  refine ⟨⟨r.saved,r.stack,r.vectors,by simp,r.fpStatus,r.threadPointer⟩,
    r.pc,r.live,?_,?_,fun p h => restrict_byte_read h ((perm p).2 (ready.read p h)),?_,view_scoped _ _⟩
  · have digest := vector_bytes out.mem (s.readReg64 .x1)
      (EthLib.Cryptography.Hash.Sha256.hash32 a) r.digest
    intro i
    exact (restricted_read8 _ _ _).trans (digest i)
  · intro p noStack noDigest
    let m := Crypto.ARM64.SHA.callMemory base s (packet a).size
    have away : ¬m.frame.Contains p := by
      intro h
      rw [show m.frame = _ from Accelerated.stack_slice s base (packet a).size] at h
      exact noStack (Crypto.HMACSHA256.regionSlice_inside _ _ _ ready.stack
        (by change _ ≤ 416;decide) p h)
    have same := r.frame p (caller_outside_delta _ ran.entry.memory.frameValid p away)
      (caller_outside_delta _ ready.output p noDigest)
    exact congrArg (Option.map fun (perm,byte) =>
      (Crypto.BlsFp6Mul.RISCV64.restrictPerm sc p perm,byte)) same
  · intro p h
    apply restrict_byte_write h
    have before := ready.write p h
    simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Bool.and_true] at before ⊢
    exact (perm p).1 ▸ before

#print axioms vector_registers
#print axioms HashReady.real
#print axioms scalar_post
#print axioms fast_post

end Crypto.BlsXmd.ARM64
