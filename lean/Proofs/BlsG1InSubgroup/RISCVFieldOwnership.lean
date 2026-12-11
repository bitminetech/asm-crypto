import Proofs.BlsG1InSubgroup.RISCVFieldRetirement
import Proofs.BlsFpMul.RISCVStandardAmbient

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Baseline (BorrowScope CallAccess EnvironmentAccess AccessEvent)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort

private def quietEvent : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem quiet_allowed (scope : BorrowScope) : EnvironmentAccess scope quietEvent :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private def staticMemory (scope : BorrowScope) : MemorySchedule scope.protected :=
  ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall (Call scope stagedCode)
open Crypto.BlsFpMul.RISCV64.StandardCall.Ambient (Environment SailEnvironment)
open Crypto.Poly1305.RISCV64 (Op ScheduledExecution observations)

private theorem static_trace {base : Addr} {scope : BorrowScope} {tick : Nat}
    {s t : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution Crypto.BlsFpMul.Standard.riscvInstructions base (staticMemory scope)
      tick s ops events t) : events = observations ops s := by
  induction run with
  | nil => rfl
  | @step tick s t op ops events decoded grants rest ih =>
    rw [ih]
    cases s
    rfl

theorem ambient_ownership {base : Addr} (c : Call base) {m : Machine}
    (board : ScalarBoard m) (state : RegistersAgree m c.cpu)
    (placement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions base c.cpu.mem)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1) :
    ∀ e ∈ observations stagedCode c.cpu, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  let sr := scope base c.cpu
  let legacy : Environment c := ⟨staticMemory sr, fun _ _ => quietEvent, fun _ _ => quiet_allowed sr⟩
  let initial := resumeRAM m c.cpu.mem
  have ready : ScalarBoard initial := board.replaceRAM _
  have view : StateAgrees initial c.cpu := by
    have same := resumeRAM_registers m c.cpu c.cpu.mem state
    simpa only [show c.cpu.write c.cpu.mem = c.cpu from by cases c.cpu; rfl] using same
  let env : SailEnvironment c := ⟨legacy,initial,ready,view,placement,ram⟩
  have complete := Crypto.BlsFpMul.RISCV64.StandardCall.Ambient.bls_fp_mul_standard.equal.referenceAndSafety c env
  obtain ⟨out,events,⟨legacyRun,_⟩,_,_,allowed⟩ := complete
  have trace : events = observations stagedCode c.cpu := static_trace legacyRun
  intro e he a ha
  exact allowed e (trace.symm ▸ he) (memoryEvent a) (List.mem_map_of_mem ha)

#print axioms ambient_ownership

end Product

namespace Sum

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFpAdd.RISCV64.Standard (Call Invocation scopeAt native_path entry_public fullCode EntryPublic)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (observations)

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu,
    pc := c.pc,
    code := ?_,
    baseAligned := c.baseAligned,
    stackAligned := c.stackAligned,
    returnAligned := c.returnAligned,
    resultAligned := c.resultAligned,
    leftAligned := c.leftAligned,
    rightAligned := c.rightAligned,
    modulusAligned := c.modulusAligned,
    codeValid := c.codeValid,
    resultValid := c.resultValid,
    separateLeft := c.separateLeft,
    separateRight := c.separateRight,
    separateCode := c.separateCode,
    separateModulus := c.separateModulus,
    left := ⟨c.left.extent, ?_⟩,
    right := ⟨c.right.extent, ?_⟩,
    modulus := ⟨c.modulus.extent, ?_⟩,
    constantsMatch := ?_,
    executable := ?_,
    writable := ?_,
    leftBound := ?_,
    rightBound := ?_,
    permissions := ?_ }

  · intro i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.code i hi
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl ⟨.inl hp, fun hit => c.separateLeft p ⟨hit, hp⟩⟩))) (c.left.read p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl ⟨.inr hp, fun hit => c.separateRight p ⟨hit, hp⟩⟩))) (c.right.read p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr hp))) (c.modulus.read p hp)
  · simpa only [view_mem, readLimbs, restricted_read64] using c.constantsMatch
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (fun j hi => Crypto.BlsFpAdd.RISCV64.Standard.code_held c j hi)]
    exact c.executable
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writable p hp)
  · simpa only [view_mem, readLimbs, restricted_read64] using c.leftBound
  · simpa only [view_mem, readLimbs, restricted_read64] using c.rightBound
  · rw [view_mem]
    exact restricted_scope sc c.cpu.mem

theorem ambient_ownership {base : Addr} (c : Call base) :
    ∀ e ∈ observations fullCode c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  let localCall := clipped c
  have trace := entry_public (show EntryPublic localCall.cpu c.cpu from ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  have allowed := (native_path localCall.toCall).borrowed_accesses localCall.permissions
  rwa [trace] at allowed

#print axioms ambient_ownership

end Sum

end Crypto.BlsG1InSubgroup.RISCV64
