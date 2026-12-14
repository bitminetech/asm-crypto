import Proofs.KzgChallenge.ARMRealEntry
import Proofs.KzgCellChallenge.ARMHashResources
import Proofs.KzgCellChallenge.ARMChildren
import Proofs.KzgCellChallenge.ARMHardwareBudget
import Proofs.KzgChallenge.ARMGrants
import Proofs.KzgChallenge.ARMCallees
import Proofs.KzgChallenge.ARMMemory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (ShaCallResult ScopedPermissions)
open Crypto.Kzg.Challenge.ARM64 (linked_readable linked_frame)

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

variable {image : Image} {base : Word} {c : Invocation image base} {s out : State}
  {head events : List InstructionObservation}

theorem framed_permissions (c : Invocation image base) : ScopedPermissions c.scope (framed c.cpu).mem :=
  c.permissions.transport (fun p => Crypto.HMACSHA256.ARM64.writeWords_perm _ _ _ _ p)

theorem fast_resources (ready : TranscriptBuilt c s) (fast : image.fast = true)
    (loaded : (text image base .sha).CodeLoaded s.mem) :
    Accelerated.Resources c.scope (shaBase image base) c.cpu.sp (c.cpu.readReg64 .x2)
      (CallSite.hash.entry image base s) c.args := by
  let work := c.args.work (c.cpu.readReg64 .x2)
  let code : Region := ⟨shaBase image base, 960⟩
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) :=
    by simp [work, exclusive]
  have fm : frame c.cpu ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) :=
    by simp [exclusive]
  have cm : code ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) :=
    by simp [code, shared, codeRegions, hashRegion, fast]
  have regs := hash_regs ready
  refine ⟨rfl, ready.running, regs.1, regs.2.1, regs.2.2.2.2, c.stackAvailable, c.stackAligned,
    c.geometry.shaLength, c.geometry.aligned _ (List.mem_append_right _ wm), work_valid c,
    c.geometry.valid _ (List.mem_append_left _ cm), fun p h => c.geometry.workStack p h.symm,
    c.geometry.readWrite _ fm _ cm, c.geometry.readWrite _ wm _ cm,
    by simpa only [text, fast, if_true] using loaded, ready.bytes.encoded,
    fun p h => ⟨_,cm,h⟩, fun p h => ⟨_,wm,h⟩, fun p h => ⟨_,fm,h⟩,
    fun p h => ready.view.readable p 1 (c.readable p h), ?_⟩
  intro p h
  change s.mem.canWrite p 1 = true
  unfold Arm64.Memory.canWrite
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ready.view.permissions (fun g => g.w && !g.x) _ _]
  exact c.writable p h

open Crypto.BlsFp12Mul.ARM64 (view view_mem restrict_byte_read restrict_byte_write view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_read8 restricted_read restricted_write)

private theorem real_read {sc : BorrowScope} {m : Arm64.Memory} {p : Word} (hit : sc.protected p)
    (granted : (restrictMem sc m).canRead p 1 = true) : m.canRead p 1 = true := by
  have reach (i : Nat) (h : i < 1) : sc.protected (p + BitVec.ofNat 64 i) := by
    have eq : i = 0 := by omega
    simpa only [eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  exact (restricted_read reach).symm.trans granted

private theorem real_write {sc : BorrowScope} {m : Arm64.Memory} {p : Word} (hit : sc.exclusive p)
    (granted : (restrictMem sc m).canWrite p 1 = true) : m.canWrite p 1 = true := by
  have reach (i : Nat) (h : i < 1) : sc.exclusive (p + BitVec.ofNat 64 i) := by
    have eq : i = 0 := by omega
    simpa only [eq, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  exact (restricted_write reach).symm.trans granted

theorem real_resources {entry real : State}
    (res : Accelerated.Resources c.scope (shaBase image base) c.cpu.sp (c.cpu.readReg64 .x2) entry c.args)
    (proj : entry = view c.scope real)
    (code : (Crypto.ARM64.SHA.program (shaBase image base)).CodeLoaded real.mem) :
    Accelerated.Resources c.scope (shaBase image base) c.cpu.sp (c.cpu.readReg64 .x2) real c.args := by
  subst entry
  refine ⟨res.pc, res.running, res.input, res.output, res.stack, res.available, res.aligned, res.length,
    res.workAligned, res.workValid, res.textValid, res.stackWork, res.stackText, res.workText, code, ?_,
    res.codeBorrow, res.workBorrow, res.stackBorrow, fun p h => real_read h (res.readable p h),
    fun p h => real_write h (res.writable p h)⟩
  have enc := res.encoded
  exact ⟨(restricted_read64 _ _ _).symm.trans enc.size, (restricted_read64 _ _ _).symm.trans enc.offset,
    (restricted_read64 _ _ _).symm.trans enc.count,
    fun j => (restricted_read8 _ _ _).symm.trans (enc.bytes j)⟩

inductive HashRun (c : Invocation image base) (s : State) : State → List InstructionObservation → Prop where
  | scalar {out trace} (slow : image.fast = false)
      (path : LinkedExecution (text image base) s trace out)
      (result : ShaCallResult (shaBase image base) s out c.args.sha trace) : HashRun c s out trace
  | sha {real out trace} (fast : image.fast = true)
      (projected : s = view c.scope real)
      (res : Accelerated.Resources c.scope (shaBase image base) c.cpu.sp (c.cpu.readReg64 .x2) real c.args)
      (ran : Accelerated.Returned c.scope (shaBase image base) c.cpu.sp (c.cpu.readReg64 .x2)
        real out c.args trace) : HashRun c s (view c.scope out) (trace.map Crypto.ARM64.SHA.Event.observation)

structure HashResult (c : Invocation image base) (s out : State) : Prop where
  abi : ProfileABI image s out
  returnAddress : out.pc = s.readReg64 .lr
  running : out.status = .Running
  frame : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p →
    out.mem.cells p = s.mem.cells p
  readable : ∀ p, c.scope.protected p → out.mem.canRead p 1 = true
  write : ∀ p, c.scope.exclusive p → out.mem.canWrite p 1 = true
  rights : ScopedPermissions c.scope out.mem

theorem HashRun.result (ready : TranscriptBuilt c s)
    (init : LinkedExecution (text image base) (framed c.cpu) head (CallSite.hash.entry image base s))
    (run : HashRun c (CallSite.hash.entry image base s) out events) :
    HashResult c (CallSite.hash.entry image base s) out := by
  have grants := (framed_permissions c).transport (fun p => init.keeps_permissions p)
  have read (p : Word) (h : c.scope.protected p) :=
    linked_readable init p 1 (framed_read c p 1 (c.readable p h))
  have write (p : Word) (h : c.scope.exclusive p) :
      (CallSite.hash.entry image base s).mem.canWrite p 1 = true := by
    have initial := framed_write c p 1 (c.writable p h)
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at initial ⊢
    exact (init.keeps_permissions p) ▸ initial
  cases run with
  | scalar slow path ret =>
    have abi := ret.abi
    refine ⟨⟨abi.nonvolatile, abi.stack, vector_registers abi.vectors, fun _ => abi.vectors,
      abi.fpsr, abi.threadPointer⟩, ret.returnAddress, ret.running, ?_,
      fun p h => linked_readable path p 1 (read p h), ?_, grants.transport path.keeps_permissions⟩
    · intro p noStack noDst
      obtain ⟨extent, entry⟩ := ret.caller
      exact ret.frame p (caller_outside_delta _ entry.stackValid p noStack)
        (caller_outside_delta _ entry.outputValid p noDst)
    · intro p h
      have before := write p h
      simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at before ⊢
      exact (path.keeps_permissions p) ▸ before
  | sha fast projected res ran =>
    have r := ran.hash.result
    have perm := Crypto.Kzg.Challenge.ARM64.Accelerated.grants ran.hash.observed
    have st := hash_stack ready
    have dst := hash_output ready
    rw [projected] at st dst ⊢
    refine ⟨⟨r.saved, r.stack, r.vectors, by simp [fast], r.fpStatus, r.threadPointer⟩,
      r.pc, r.live, ?_, fun p h => restrict_byte_read h ((perm p).2 (res.readable p h)), ?_, view_scoped _ _⟩
    · intro p noStack noDst
      rw [st] at noStack
      rw [dst] at noDst
      exact congrArg (Option.map fun (perm, byte) =>
        (Crypto.BlsFp6Mul.RISCV64.restrictPerm c.scope p perm, byte)) (ran.frame p noStack noDst)
    · intro p h
      apply restrict_byte_write h
      have before := res.writable p h
      simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at before ⊢
      exact (perm p).1 ▸ before

#print axioms HashRun.result
end Crypto.Kzg.CellChallenge.ARM64
