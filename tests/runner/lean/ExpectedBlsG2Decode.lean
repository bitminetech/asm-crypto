import Proofs.BlsG2DecodeEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Decode

open Crypto.Baseline
open BlsG2Uncompress (Input canonical decode_encode)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.Exports (decodeG2Export)

private theorem exportStatus (bytes : Input) :
    status bytes = if (decodeG2Export (packBytes bytes)).toOption.isSome then 0 else 10 := by
  rw [status, export_agrees]
  unfold reference
  cases decoded bytes <;> rfl

private theorem exportPoint (bytes : Input) (point : BlsG2Neg.Point)
    (ok : reference bytes = some point) :
    (decodeG2Export (packBytes bytes)).toOption =
      some (packBytes (G2.compress (BlsG2Double.decode point))) ∧ BlsG2Neg.Valid point := by
  rw [export_agrees]
  unfold reference at ok
  cases h : decoded bytes with
  | none => simp [h] at ok
  | some p =>
    simp [h] at ok
    subst point
    simp [decode_encode, canonical]

example {bytes : Input} {point : BlsG2Neg.Point} (ok : reference bytes = some point) :
    BlsG2Double.onCurve (BlsG2Double.decode point) ∧
      G2.inSubgroup (BlsG2Double.decode point) = true := by
  rw [reference_compose] at ok
  cases parsed : BlsG2Uncompress.reference bytes with
  | none => simp [parsed] at ok
  | some p =>
    simp [parsed] at ok
    obtain ⟨rfl, member⟩ := ok
    exact ⟨BlsG2Uncompress.output_onCurve parsed, member⟩

namespace ARM64

example : instructionBound = 11083725 := rfl
open BlsG2Uncompress.ARM64 (inputBytes)

open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation observedAccessEvent)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

def expectedRun {base : Address} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    ∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩

def expected : Crypto.HMACSHA256.BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := fun {base} c => BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := expectedRun
  costed := fun c env _ events out cost => expectedRun c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

example (s : Arm64.State) : (BlsG2Uncompress.ARM64.input s).bytes = 96 := rfl
example (s : Arm64.State) : (outputPoint s).bytes = 288 := rfl
example (s : Arm64.State) : (stack s).bytes = 3888 := rfl

example : Stateless.Equal expected.requirements := bls_g2_decode.equal

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.readReg64 .x0 =
      (if (decodeG2Export (packBytes (inputBytes c.cpu))).toOption.isSome then 0 else 10) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status.trans (exportStatus _), h.pc, h.stack⟩

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (reject : reference (inputBytes c.cpu) = none) (p : Address)
    (owned : (outputPoint c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) (fun hit => c.invocation.outputApart p ⟨owned, hit⟩) (.inl reject)

example {base : Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (p : BlsG2Neg.Point) (ok : reference (inputBytes c.cpu) = some p) :
    (decodeG2Export (packBytes (inputBytes c.cpu))).toOption =
      some (packBytes (G2.compress
        (BlsG2Double.decode (BlsG2Double.readPoint out.mem (outputPoint c.cpu).base)))) ∧
    BlsG2Neg.Valid (BlsG2Double.readPoint out.mem (outputPoint c.cpu).base) := by
  rw [h.output p ok]
  exact exportPoint _ _ ok

end ARM64

namespace RISCV64

example : instructionBound = 27088192 := rfl
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
open BlsG2Uncompress.RISCV64 (callerBytes)
open BlsG2Double (readPoint)

def expectedRun {base : Addr} (c : Call base) (env : Environment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, BlsClearCofactor.RISCV64.Retirement env.schedule 0 env.initial c.cpu events final out ∧
      Tracked env.schedule 0 env.initial c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.initial final

def expected : Crypto.HMACSHA256.BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses := List.map Crypto.RISCV64.memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c out => Result base c.cpu out
  stepBound := fun _ => instructionBound
  scheduled := expectedRun
  costed := fun c env profile events out cost =>
    expectedRun c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

example (s : CPU) : (callerInput s).bytes = 96 := rfl
example (s : CPU) : (callerOutput s).bytes = 288 := rfl
example (s : CPU) : (fullStack s).bytes = 3904 := rfl

example : Stateless.Equal expected.requirements := bls_g2_decode.equal

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 =
      (if (decodeG2Export (packBytes (callerBytes c.cpu))).toOption.isSome then 0 else 10) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status.trans (exportStatus _), h.pc, h.stack, h.gp, h.tp⟩

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (reject : reference (callerBytes c.cpu) = none) (p : Addr)
    (owned : (callerOutput c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) (fun hit => c.res.memory.stackOutput p ⟨hit, owned⟩) (.inl reject)

example {base : Addr} {c : Call base} (env : Environment c) (events : List (List Access))
    (out : CPU) (h : SailExecution c env events out) :
    ∃ final, BlsClearCofactor.RISCV64.Retirement env.schedule 0 env.initial c.cpu events final out ∧
      Tracked env.schedule 0 env.initial c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.initial final := h

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (p : BlsG2Neg.Point) (ok : reference (callerBytes c.cpu) = some p) :
    (decodeG2Export (packBytes (callerBytes c.cpu))).toOption =
      some (packBytes (G2.compress (BlsG2Double.decode (readPoint out.mem (c.cpu.reg 11#5))))) ∧
    BlsG2Neg.Valid (readPoint out.mem (c.cpu.reg 11#5)) := by
  rw [h.point p ok]
  exact exportPoint _ _ ok

end RISCV64

namespace X86_64

set_option maxRecDepth 130000 in
example : instructionBound false = 17484713 := by decide +kernel

set_option maxRecDepth 130000 in
example : instructionBound true = 13189901 := by decide +kernel
open X86
open BlsG2Uncompress.X86_64 (callerInput)

open Crypto.X86_64 (Event ReportedAccess)

def expectedRun {adx : Bool} {base : Val} (c : Caller adx base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  Scheduled adx base c.authority env 0 c.cpu events out ∧
    ∃ serial, Serial adx base c.authority c.cpu events serial

def expected (adx : Bool) : Crypto.HMACSHA256.BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller adx
  Environment := fun {base} c => Crypto.X86_64.Environment (scope adx base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope adx base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := CallerResult
  stepBound := fun _ => instructionBound adx
  scheduled := expectedRun
  costed := fun c env profile events out cost =>
    expectedRun c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

example (s : Cpu) : (callerInput s).bytes = 96 := rfl
example (s : Cpu) : (callerOutput s).bytes = 288 := rfl
example (s : Cpu) : (fullStack s).bytes = 3984 := rfl
example : Stateless.Equal (expected false).requirements := bls_g2_decode.equal
example : Stateless.Equal (expected true).requirements := ADX.bls_g2_decode.equal

example {adx : Bool} {base : Val} (c : Caller adx base) (out : Cpu) (h : (specification adx).result c out) :
    out.regs.get .rax =
      (if (decodeG2Export (packBytes (callerEncoded c.cpu))).toOption.isSome then 0 else 10) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) :=
  ⟨h.functional.status.trans (exportStatus _), h.functional.abi.stack, h.functional.abi.returnPC⟩

example {adx : Bool} {base : Val} (c : Caller adx base) (out : Cpu) (h : (specification adx).result c out)
    (reject : reference (callerEncoded c.cpu) = none) (p : Val)
    (owned : (callerOutput c.cpu).Contains p) :
    out.mem.read p = c.cpu.mem.read p :=
  h.functional.rollback reject p owned

example {adx : Bool} {base : Val} (c : Caller adx base) (out : Cpu) (h : (specification adx).result c out)
    (p : BlsG2Neg.Point) (ok : reference (callerEncoded c.cpu) = some p) :
    (decodeG2Export (packBytes (callerEncoded c.cpu))).toOption =
      some (packBytes (G2.compress (BlsG2Double.decode (callerPoint c.cpu out)))) ∧
    BlsG2Neg.Valid (callerPoint c.cpu out) := by
  rw [h.functional.success p ok]
  exact exportPoint _ _ ok

end X86_64

end Crypto.BlsG2Decode
