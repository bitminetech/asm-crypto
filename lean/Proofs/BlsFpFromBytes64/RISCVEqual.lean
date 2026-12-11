import Proofs.BlsFpFromBytes64.RISCVComplete
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem view_register restrictMem restricted_scope restricted_read8 restricted_read64 restricted_exec restore_replay)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (Words)

private theorem view_words (sc : BorrowScope) (s : CPU) (p : Addr) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [readWords, view_mem, restricted_read64]

private theorem view_input (sc : BorrowScope) (s : CPU) (p : Addr) :
    inputAt (view sc s).mem p = inputAt s.mem p := by
  simp only [inputAt, octets, view_mem, restricted_read8]

noncomputable def Caller.clipped {base : Addr} (c : Caller base) : Invocation base where
  toCaller := {
    c with
    cpu := view (scopeAt base c.cpu) c.cpu
    loaded := by
      intro im i fits
      change UInt8.ofBitVec ((restrictMem (scopeAt base c.cpu) c.cpu.mem).read8
        (im.address base + BitVec.ofNat 64 i)) = _
      rw [restricted_read8]
      exact c.loaded im i fits
    executable := by
      intro im
      change (restrictMem (scopeAt base c.cpu) c.cpu.mem).canExec (im.address base) (byteLength im.bytes + 2) = true
      rw [restricted_exec (scope := scopeAt base c.cpu) (m := c.cpu.mem) (by
        intro i fits
        exact .inl (.inl ⟨im, caller_region_contains_offset _ (c.codeValid im) _ fits⟩))]
      exact c.executable im
    readInput := fun p hit => restrict_byte_read (.inl (.inr (.inr hit))) (c.readInput p hit)
    readTable := fun t p hit => restrict_byte_read (.inl (.inr (.inl ⟨t, hit⟩))) (c.readTable t p hit)
    readStack := fun p hit => restrict_byte_read (.inr (.inr hit)) (c.readStack p hit)
    writeOutput := fun p hit => restrict_byte_write (.inl hit) (c.writeOutput p hit)
    writeStack := fun p hit => restrict_byte_write (.inr hit) (c.writeStack p hit)
    mulModulus := (view_words _ _ _).trans c.mulModulus
    mulInverse := (restricted_read64 _ _ _).trans c.mulInverse
    addModulus := (view_words _ _ _).trans c.addModulus
    squaredValue := (congrArg Words.value (view_words _ _ _)).trans c.squaredValue
    cubedValue := (congrArg Words.value (view_words _ _ _)).trans c.cubedValue }
  permissions := restricted_scope _ _

private theorem Path.restore {start s t : CPU} {sc : BorrowScope} {events : List (List Access)}
    (path : Path start s events t) (actual original : CPU) (entry : s = view sc actual)
    (pc : start.pc = original.pc) :
    ∃ out, Path original actual events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, entry, fun _ _ => rfl⟩
  | segment im front _ ih =>
    obtain ⟨mid, head, projected, headFrame⟩ := restore_replay front actual entry
    obtain ⟨out, tail, endpoint, tailFrame⟩ := ih mid projected
    have addr : im.addr start = im.addr original := congrArg im.address pc
    rw [addr] at head
    exact ⟨out, .segment im head tail, endpoint, fun p away => (tailFrame p away).trans (headFrame p away)⟩

structure Caller.Environment {base : Addr} (c : Caller base) where
  schedule : MemorySchedule (scopeAt base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt base c.cpu)

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Caller base) (env : c.Environment)
    (events : List (List Access)) (out : EndState) : Prop :=
  SailRun env.schedule 0 env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

structure Result {base : Addr} (c : Caller base) (out : CPU) : Prop where
  value : (readWords out.mem (output c.cpu).base).value =
    representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  status : out.reg 10#5 = 0
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (slotReg i.val) = c.cpu.reg (slotReg i.val)
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  shared : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem complete_call {base : Addr} (c : Caller base) (env : c.Environment) :
    ∃ out, SailExecution c env (trace c.clipped.cpu) out ∧ Result c out.1 ∧
      ∀ e ∈ trace c.clipped.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  let sc := scopeAt base c.cpu
  obtain ⟨path, native⟩ := full_execution c.clipped
  have rights := path.borrowed_accesses c.clipped.permissions
  obtain ⟨serial, full, projected, frame⟩ := path.restore (sc := sc) c.cpu c.cpu rfl rfl
  have placed : Placed c.cpu c.cpu := ⟨fun i => by rw [Image.addr, c.pc]; exact c.loaded i,
    fun i => by rw [Image.addr, c.pc]; exact c.executable i, (original_placed c.clipped).even⟩
  obtain ⟨final, scheduled, held⟩ :=
    full.scheduled env.schedule 0 placed env.placement.held (BorrowAgreement.refl _ _) rights
  obtain ⟨machine, sail, agree, system⟩ := scheduled.to_sail env.placement rights env.board env.initial
  have regs (r : Reg) : final.reg r = (returned c.clipped.cpu).reg r := by
    rw [projected, view_register]
    simp only [CPU.reg, held.registers]
  have ret : final.pc = (returned c.clipped.cpu).pc := held.pc.symm.trans (congrArg CPU.pc projected).symm
  have words : readWords final.mem (output c.cpu).base = readWords serial.mem (output c.cpu).base := by
    apply read_field_agree _ c.outputValid
    intro p hit
    exact (held.memory p (.inr (.inl hit))).symm
  have value := native.value
  change (readWords (returned c.clipped.cpu).mem (output c.cpu).base).value =
    representative (reference (inputAt (view sc c.cpu).mem (input c.cpu).base)) at value
  rw [projected, view_words, view_input] at value
  exact ⟨(final, machine), ⟨sail, agree, system⟩, ⟨(congrArg Words.value words).trans value,
    (regs _).trans native.status, ret.trans native.pc, (regs _).trans native.stack,
    fun i => (regs _).trans (native.saved i), ⟨(regs _).trans native.platform.1, (regs _).trans native.platform.2⟩,
    fun p inside outside => (held.memory p inside).symm.trans (frame p outside)⟩, rights⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt _ c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick state := env.permitted tick state.1
  result := fun c out => Result c out.1
  stepBound := fun _ => traceCount
  scheduled := SailExecution
  costed := fun {_base} c env _ events out cost =>
    SailExecution c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.clipped.cpu b.clipped.cpu

private theorem recorded {base : Addr} (c : Caller base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem complete_execution : specification.Complete := by
  intro base call env
  obtain ⟨out, scheduled, result, rights⟩ := complete_call call env
  exact ⟨out, trace call.clipped.cpu, scheduled, (trace_count _).le, result, recorded call rights⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, rightsA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, rightsB⟩ := complete_call b envB
  rw [← public_trace a.clipped b.clipped same] at pathB rightsB
  exact ⟨outA, outB, trace a.clipped.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩⟩

namespace bls_fp_from_bytes64

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp_from_bytes64
end Crypto.BlsFpFromBytes64.RISCV64
