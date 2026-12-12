import Proofs.Ed25519PointDecode.X86ChildTrace
import Proofs.Ed25519PointDecode.RISCV64FieldValues
import Proofs.Ed25519PointAdd.X86FieldReplay

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg Environment)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointEncode.X86_64 (idle)
open Crypto.Ed25519.PointAdd.X86_64 (idleReplay addIdleReplay subIdleReplay)
open EthLib.Base.ByteOrder (ofLE)

def childInstructionBound : Nat := Crypto.Ed25519.FePow.X86_64.instructionBound

structure ChildResult (base : Val) (auth : Authority) (s out : Cpu) (events : List Event)
    (op : FieldOperation) (destination : Val) (result : PointEncode.Encoding) (scratch : Val → Prop) : Prop where
  path : NativePath base auth s events out
  trace : ChildTrace base op s events
  bound : events.length ≤ childInstructionBound
  bytes : fieldAt out destination = result
  live : out.ms = none
  status : out.regs.get .rax = 0
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returned : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  writes : ∀ e ∈ events, ∀ p,
    Crypto.X86_64.ObservedByte e.2.2 true p → (fieldRegion destination).Contains p ∨ scratch p

theorem ChildResult.keeps {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    {op : FieldOperation} {destination : Val} {result : PointEncode.Encoding} {scratch : Val → Prop}
    (h : ChildResult base auth s out events op destination result scratch) (p : Val)
    (away : ¬(fieldRegion destination).Contains p) (offScratch : ¬scratch p) :
    out.mem.read p = s.mem.read p :=
  h.path.keeps p (fun e hit write => (h.writes e hit p write).elim away offScratch)

theorem serialMultiply {base : Val} (c : Crypto.Ed25519.FeMul.X86_64.Standard.Invocation (mulBase base)) :
    ∃ out events, ChildResult base c.authority c.cpu out events .mul (c.cpu.regs.get .rdx)
      (mul (fieldAt c.cpu (c.cpu.regs.get .rdi)) (fieldAt c.cpu (c.cpu.regs.get .rsi)))
      (fun p => (Crypto.Ed25519.FeMul.X86_64.scratchRegion c.cpu).Contains p) := by
  obtain ⟨out, events, native, scheduled, bound, result, owned⟩ :=
    Crypto.Ed25519.FeMul.X86_64.Standard.scheduledMul c (idle _)
  have replay := (idleReplay native scheduled) ▸ native
  refine ⟨out, events, ⟨.ofMultiply replay, .mul c replay, ?_, ?_, result.live, result.status, result.stack,
    result.returns, result.regs, ?_⟩⟩
  · exact bound.trans (by decide)
  · exact result.exactBytes
  · intro e found p write
    exact (owned e found).2.1 p write

theorem serialAdd {base : Val} (c : Crypto.Ed25519.Add.X86_64.Standard.Invocation (addBase base)) :
    ∃ out events, ChildResult base c.authority c.cpu out events .add (c.cpu.regs.get .rdx)
      (add (fieldAt c.cpu (c.cpu.regs.get .rdi)) (fieldAt c.cpu (c.cpu.regs.get .rsi)))
      (fun _ => False) := by
  obtain ⟨out, events, native, scheduled, bound, result, owned⟩ :=
    Crypto.Ed25519.Add.X86_64.Standard.scheduledAdd c (idle _)
  have replay := (addIdleReplay native scheduled) ▸ native
  refine ⟨out, events, ⟨.ofAdd replay, .add replay, ?_, ?_, result.live, result.status, result.stack,
    result.returns, result.regs, ?_⟩⟩
  · exact bound.trans (by decide)
  · apply RISCV64.exactFieldBytes
    change _ = ofLE (Crypto.Ed25519.Add.reference _ _)
    rw [Crypto.Ed25519.Add.reference_value]
    exact result.exactRepresentative
  · intro e found p write
    exact Or.inl ((owned e found).2.1 p write)

theorem serialSub {base : Val} (c : Crypto.Ed25519.Sub.X86_64.Standard.Invocation (subBase base)) :
    ∃ out events, ChildResult base c.authority c.cpu out events .sub (c.cpu.regs.get .rdx)
      (sub (fieldAt c.cpu (c.cpu.regs.get .rdi)) (fieldAt c.cpu (c.cpu.regs.get .rsi)))
      (fun _ => False) := by
  obtain ⟨out, events, native, scheduled, bound, result, owned⟩ :=
    Crypto.Ed25519.Sub.X86_64.Standard.scheduledSub c (idle _)
  have replay := (subIdleReplay native scheduled) ▸ native
  refine ⟨out, events, ⟨.ofSub replay, .sub replay, ?_, ?_, result.live, result.status, result.stack,
    result.returns, result.regs, ?_⟩⟩
  · exact bound.trans (by decide)
  · apply RISCV64.exactFieldBytes
    change _ = ofLE (Crypto.Ed25519.Sub.reference _ _)
    rw [Crypto.Ed25519.Sub.reference_value]
    exact result.exactRepresentative
  · intro e found p write
    exact Or.inl ((owned e found).2.1 p write)

private theorem idle_state (scope : BorrowScope) (tick : Nat) (s : Cpu) :
    ({s with mem := (idle scope).memory tick s} : Cpu) = s := by cases s; rfl

private theorem freezeSerial {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
    {scope : BorrowScope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : Crypto.Ed25519.Freeze.X86_64.ScheduledExecution bytes base auth (idle scope) tick s events out) :
    ∃ ops, Crypto.Ed25519.Freeze.X86_64.Replay bytes base auth s ops events out := by
  induction run with
  | nil => exact ⟨[], .nil _⟩
  | step live fetched form seen rights tail ih =>
    rw [idle_state] at fetched ih
    obtain ⟨ops, h⟩ := ih
    exact ⟨_ :: ops, .step live fetched form seen rights h⟩

theorem serialFreeze {base : Val}
    (c : Crypto.Ed25519.Freeze.X86_64.Standard.Invocation (freezeBase base)) :
    ∃ out events, ChildResult base c.authority c.cpu out events .freeze (c.cpu.regs.get .rsi)
      (freeze (fieldAt c.cpu (c.cpu.regs.get .rdi))) (fun _ => False) := by
  obtain ⟨out, a, b, observed, scheduled, bound, result, owned⟩ :=
    Crypto.Ed25519.Freeze.X86_64.Standard.scheduledFreeze c (idle _)
  obtain ⟨_, replay⟩ := freezeSerial scheduled
  refine ⟨out, a ++ b, ⟨.ofFreeze replay, .freeze c.live observed, ?_, ?_, result.live, result.status, result.stack,
    result.returns, result.regs, ?_⟩⟩
  · exact bound.trans (by decide)
  · apply RISCV64.exactFieldBytes
    change _ = ofLE (Crypto.Ed25519.Freeze.rfcFreeze _)
    rw [Crypto.Ed25519.Freeze.rfcFreeze_value]
    exact result.fieldValue
  · intro e found p write
    exact .inl ((owned e found).2.1 p write)

open Crypto.Ed25519.FePow.X86_64 (Call LinkedReplay instructionBound borrowScope stackArea
  SameCallerPublic ambient_rel_result run_serial serial_paired)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem serialPower {base : Val} (c : Call (powBase base)) :
    ∃ out events, ChildResult base c.auth c.cpu out events .pow (c.cpu.regs.get .rdx)
      (Crypto.Ed25519.FePow.foldedReference (fieldAt c.cpu (c.cpu.regs.get .rdi))
        (fieldAt c.cpu (c.cpu.regs.get .rsi))) (fun p => (stackArea c.cpu).Contains p) := by
  have agreed : SameCallerPublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, bound, serial, _⟩ := serial_paired agreed
  have result := run_serial c
  have owned := serial.borrowed_accesses c.permissions
  refine ⟨Crypto.Ed25519.FePow.X86_64.serial (powBase base) c.cpu, events,
    ⟨.ofPower serial ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩, .pow c serial,
      bound, ?_, result.live, result.status, result.sp, result.pc, result.callee, ?_⟩⟩
  · exact result.value
  · intro e found p write
    exact ((owned e found).2.1 p write).symm

end Crypto.Ed25519.PointDecode.X86_64
