import Proofs.Poly1305.ARM64EmitTrace
import Proofs.Poly1305.ARM64Scheduling
import Proofs.Poly1305.Tag
import Proofs.HMACSHA256.BorrowedNative
import Proofs.Keccak256.WordFrame

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords)
open Crypto.ChaCha20 (readBytes)

def emitStateRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 64⟩
def tagRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 16⟩
def emitImageRegion (base : Word) : Region := ⟨base, 52⟩

def emitScope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (emitStateRegion s).Contains p ∨ (emitImageRegion base).Contains p
  exclusive p := (tagRegion s).Contains p

def accumulator (s : Arm64.State) : Nat :=
  let p := (emitStateRegion s).base
  accValue (s.mem.read64 p) (s.mem.read64 (p + 8#64)) (s.mem.read64 (p + 16#64))

def addend (s : Arm64.State) : Nat :=
  let p := (emitStateRegion s).base
  packWords (s.mem.read64 (p + 48#64)) (s.mem.read64 (p + 56#64))

structure EmitInvocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  code : (emitImage base).CodeLoaded cpu.mem
  running : cpu.status = .Running
  stackAligned : cpu.spAligned = true
  stateAligned : (emitStateRegion cpu).base.toNat % 8 = 0
  tagAligned : (tagRegion cpu).base.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stateExtent : (emitStateRegion cpu).Valid
  tagExtent : (tagRegion cpu).Valid
  imageExtent : (emitImageRegion base).Valid
  tagState : (tagRegion cpu).Disjoint (emitStateRegion cpu)
  tagImage : (tagRegion cpu).Disjoint (emitImageRegion base)
  stateRead : ∀ p, (emitStateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  tagWrite : ∀ p, (tagRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  reduced : accumulator cpu < 2 * modulus
  permissions : ScopedPermissions (emitScope base cpu) cpu.mem

def EmitInvocation.Environment {base : Word} (call : EmitInvocation base) :=
  BorrowEnvironment (emitScope base call.cpu) (fun _ => True)

private theorem EmitInvocation.entry {base : Word} (call : EmitInvocation base) : EmitMemory call.cpu := by
  have read (i : Nat) (fits : i + 8 ≤ 64) := caller_region_read _ _ call.stateExtent call.stateRead i 8 fits
  have write (i : Nat) (fits : i + 8 ≤ 16) := caller_region_write _ _ call.tagExtent call.tagWrite i 8 fits
  exact ⟨by simpa using read 0 (by decide), read 8 (by decide), read 16 (by decide),
    read 48 (by decide), read 56 (by decide), by simpa using write 0 (by decide), write 8 (by decide)⟩

structure EmitResult {base : Word} (call : EmitInvocation base) (out : Arm64.State) : Prop where
  tag : readBytes out.mem (tagRegion call.cpu).base 16 =
    EthLib.Base.ByteOrder.toLE 16 (accumulator call.cpu % modulus + addend call.cpu)
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  unchanged : ∀ p, (emitScope base call.cpu).protected p → ¬(tagRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
private theorem emit_result {base : Word} (call : EmitInvocation base) (out serial : Arm64.State)
    (serialEq : serial = runDecoded emitProgram call.cpu) (serialABI : ModeledCPUABI call.cpu serial)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (emitScope base call.cpu).protected serial.mem out.mem) : EmitResult call out := by
  have effect := emit_execute call.cpu call.entry
  dsimp only at effect
  rw [← serialEq] at effect
  let p := (tagRegion call.cpu).base
  let words := emitTag call.cpu
  let digit : Nat → Word := fun i => if i = 0 then words.1 else words.2
  have memory : serial.mem = writeWords call.cpu.mem p digit 2 := by
    rw [effect.1]
    simp only [writeWords, digit, p, words, tagRegion, Nat.reduceMul, if_pos rfl, if_neg (by decide : ¬1 = 0),
      BitVec.add_zero]
  have readback (i : Nat) (hi : i < 2) :
      out.mem.read64 (p + BitVec.ofNat 64 (8 * i)) = digit i := by
    trans serial.mem.read64 (p + BitVec.ofNat 64 (8 * i))
    · apply read64_eq_of_cells
      intro k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (cells _ (.inr (caller_region_contains_offset _ call.tagExtent _ (by
        change 8 * i + k.val < 16
        have := k.isLt
        omega)))).symm
    · rw [memory]
      exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ 2 i hi (by decide)
  have low : out.mem.read64 p = words.1 := by simpa [digit] using readback 0 (by decide)
  have high := readback 1 (by decide)
  change out.mem.read64 (p + 8#64) = words.2 at high
  refine ⟨?_, (congrArg Arm64.State.pc cpu).symm.trans effect.2.1,
    (congrArg Arm64.State.status cpu).symm.trans (effect.2.2.trans call.running), ?_, ?_⟩
  · change readBytes out.mem p 16 = _
    exact tag_reference call.cpu.mem out.mem (emitStateRegion call.cpu).base p low high call.reduced
  · refine ⟨?_, (congrArg Arm64.State.sp cpu).symm.trans serialABI.stack,
      (congrArg Arm64.State.vregs cpu).symm.trans serialABI.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans serialABI.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans serialABI.threadPointer⟩
    trans nonvolatile serial
    · funext i
      simpa only [projection_read64] using
        congrArg (fun s : Arm64.State => s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) cpu.symm
    · exact serialABI.nonvolatile
  · intro a held outside
    refine (cells a held).symm.trans ?_
    rw [memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 a
      (caller_outside_delta (tagRegion call.cpu) call.tagExtent a outside)

private theorem scheduled_emit {base : Word} (call : EmitInvocation base) (env : call.Environment) :
    ∃ out obs, Replay (emitImage base) call.cpu emitProgram obs (runDecoded emitProgram call.cpu) ∧
      ScheduledExecution (emitImage base) env 0 call.cpu obs out ∧ obs.length ≤ 13 ∧ EmitResult call out ∧
      ∀ e ∈ obs, CallAccess (emitScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨obs, replay⟩ := emit_replay call.cpu call.entry call.code call.pc call.running
  have allowed := checkStraightLine_permitted emit_image_checked
  obtain ⟨out, actual, cpu, cells⟩ := replay.scheduled allowed env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨out, obs, replay, actual, by rw [replay.event_count]; decide,
    emit_result call out _ rfl (emit_abi replay (fun _ hit => hit)) cpu cells,
    replay.borrowed_accesses allowed call.permissions⟩

def emitSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := EmitInvocation
  Environment := EmitInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => emitScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := EmitResult
  stepBound := fun _ => 13
  scheduled := fun {base} call env events out => ScheduledExecution (emitImage base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (emitImage base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := SameHelperAddresses a.cpu b.cpu

namespace poly1305_emit

def requirements : Stateless.Requirements := emitSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine emitSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_emit call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_emit a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_emit b envB
    rw [← emit_public_trace serialA serialB same] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_emit
end Crypto.Poly1305.ARM64
