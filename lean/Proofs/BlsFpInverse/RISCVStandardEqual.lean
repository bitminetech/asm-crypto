import Proofs.BlsFpInverse.RISCVStandardPaired
import Proofs.BlsFpInverse.RISCVStandardSchedule
import Proofs.RISCV64.Generated.SailBlsFpInverseStandardPreludeDecode
import Proofs.RISCV64.Generated.SailBlsFpInverseStandardTailDecode
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (FieldElement)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

/-- The top-level caller bounds machine permissions to this leaf's borrow.
A nested caller can instead carry permission evidence for its enclosing borrow. -/
structure ClosedInvocation (base : Addr) where
  call : Invocation base
  permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base call.cpu) call.cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Invocation base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ (front middle back : List (List Access)) (mEntry mPower mReturn final : Machine)
    (afterEntry enteredChild afterChild : CPU),
    events = front ++ (callEvents base ++ (middle ++ back)) ∧
    Crypto.BlsFpPow.RISCV64.Standard.ProductSail env.schedule 0 env.machine c.cpu front mEntry afterEntry ∧
    stepScalar.run (resumeRAM mEntry (env.schedule.advance front.length afterEntry)) =
      .ok (some linkInstruction) mPower ∧
    enteredChild = linkStep (afterEntry.write (env.schedule.advance front.length afterEntry)) ∧
    Crypto.BlsFpPow.RISCV64.Standard.SailPath env.schedule (front.length + 1)
      mPower enteredChild middle mReturn afterChild ∧
    Crypto.BlsFpPow.RISCV64.Standard.ProductSail env.schedule (front.length + 1 + middle.length)
      mReturn afterChild back final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

def inputBytes (s : CPU) : FieldElement := toLE 48 (inputValue s)
def resultBytes (s out : CPU) : FieldElement := toLE 48 (readLimbs out.mem (outputArea s).base).value

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  output : resultBytes c.cpu out = reference (inputBytes c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem scheduled_result {base : Addr} (c : Invocation base) {serial out : CPU}
    (result : SerialResult c serial) (platform : ∀ r, r = 3#5 ∨ r = 4#5 → serial.reg r = c.cpu.reg r)
    (same : BorrowAgreement (scope base c.cpu).protected serial out) : Result c out := by
  have read : ReadSame out.mem serial.mem (outputArea c.cpu) :=
    fun p inside => (same.memory p (.inr (.inl inside))).symm
  have words := read.limbs c.output.extent (by change 48 ≤ 48; decide)
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, (regs _).trans result.code, same.pc.symm.trans result.pc, (regs _).trans result.stack,
    fun i => (regs _).trans (result.saved i), fun r h => (regs _).trans (platform r h),
    fun p held offStack offOutput => (same.memory p held).symm.trans (result.frame p offStack offOutput)⟩
  unfold resultBytes
  rw [words, result.value]
  unfold inputBytes reference inverseValue
  have fits : inputValue c.cpu < 256 ^ 48 := by
    have bound := (readLimbs c.cpu.mem (inputArea c.cpu).base).value_lt
    rw [show Crypto.X25519.Add.B ^ 6 = 256 ^ 48 by decide] at bound
    exact bound
  rw [ofLE_toLE, Nat.mod_eq_of_lt fits]

private theorem held_power {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (powAt base) (scope base c.cpu).protected := by
  constructor
  · intro i fit
    exact .inl (.inr (.inl (caller_region_contains_offset (powerArea base)
      c.powerPlacement.window.noWrap i fit)))
  · intro i fit
    exact .inl (.inr (.inr (.inl (caller_region_contains_offset (productArea base)
      c.productPlacement.window.noWrap i fit))))

private theorem link_borrowed {base : Addr} (c : Invocation base)
    (g : List Access) (inCall : g ∈ callEvents base) (a : Access) (member : a ∈ g) :
    CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain rfl := List.mem_singleton.mp inCall
  obtain rfl := List.mem_singleton.mp member
  refine ⟨?_, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩
  intro p used
  change ∃ i < 4, p = (base + 46#64) + BitVec.ofNat 64 i at used
  obtain ⟨i, fits, rfl⟩ := used
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 46 = 46#64 from rfl, ← BitVec.ofNat_add]
  have bound : 46 + i < (inverseArea base).bytes := by
    change 46 + i < 84
    omega
  exact .inl (.inl (caller_region_contains_offset (inverseArea base)
    c.inversePlacement.window.noWrap (46 + i) bound))

theorem prelude_valid : (preludeImage.all fun data => (decodeChunk data).any validPoly) = true := by
  decide +kernel

theorem tail_valid : (tailImage.all fun data => (decodeChunk data).any validPoly) = true := by
  decide +kernel

theorem prelude_decode (m : Machine) (idx : Nat) (profile : DecodeProfile m) (fits : idx < preludeImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk preludeImage m idx := by
  apply blsfpinversestandardpreludeDecodeAtStarts m profile
  have starts := Option.some.inj blsfpinversestandardpreludeDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr fits

theorem tail_decode (m : Machine) (idx : Nat) (profile : DecodeProfile m) (fits : idx < tailImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk tailImage m idx := by
  apply blsfpinversestandardtailDecodeAtStarts m profile
  have starts := Option.some.inj blsfpinversestandardtailDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr fits

private theorem run_scheduled {base : Addr} (c : ClosedInvocation base) (env : c.call.Environment)
    {events : List (List Access)} {serial : CPU} (native : Native c.call events serial) :
    ∃ out, SailExecution env events out ∧ Result c.call out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.call.cpu) a := by
  have platform := native.platform
  cases native with
  | @call s front middle back prologue power powered tail =>
    have prefixRights := prologue.borrowed_accesses c.permissions
    have childPermissions := c.permissions.preserved (prelude_permissions c.call.cpu)
    have midRights := power.borrowed childPermissions
    have tailPermissions := c.permissions.preserved powered.permission
    have endRights := tail.borrowed_accesses tailPermissions
    obtain ⟨mEntry, afterEntry, first, entryView, entryStable, entryAgrees⟩ :=
      schedule_segment (env := env.schedule) (prelude_access c.call) prologue c.permissions 0
        (BorrowAgreement.refl _ _) prelude_valid prelude_decode env.board env.initial
    obtain ⟨mPower, enteredChild, link, enteredEq, childView, linkStable, childAgrees⟩ :=
      schedule_link c.call (env := env.schedule) front.length entryAgrees (env.board.of_system entryStable) entryView
    obtain ⟨afterChild, middleSchedule, middleAgrees⟩ :=
      power.schedule env.schedule (held_power c.call) midRights (front.length + 1) enteredChild childAgrees
    obtain ⟨mReturn, childRun, afterView, powerStable⟩ :=
      middleSchedule.to_sail ⟨held_power c.call, env.ram⟩ midRights
        (env.board.of_system (entryStable.trans linkStable)) childView
    obtain ⟨final, out, last, outView, tailStable, outAgrees⟩ :=
      schedule_segment (env := env.schedule) (tail_access powered) tail tailPermissions
        (front.length + 1 + middle.length) middleAgrees tail_valid tail_decode
        (env.board.of_system ((entryStable.trans linkStable).trans powerStable)) afterView
    refine ⟨out, ⟨front, middle, back, mEntry, mPower, mReturn, final, afterEntry, enteredChild,
      afterChild, rfl, first, link, enteredEq, childRun, last, outView,
      ((entryStable.trans linkStable).trans powerStable).trans tailStable⟩,
      scheduled_result c.call (serial_result powered) platform outAgrees, ?_⟩
    intro e observed a member
    obtain ⟨access, inside, rfl⟩ := List.mem_map.mp member
    simp only [List.mem_append] at observed
    rcases observed with h | h | h | h
    · exact prefixRights e h access inside
    · exact link_borrowed c.call e h access inside
    · exact midRights e h access inside
    · exact endRights e h access inside

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ClosedInvocation
  Environment c := c.call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.call.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result c := Result c.call
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env profile events out cost => SailExecution env events out ∧ cost = (events.map profile).sum
  samePublic c d := SamePublic c.call d.call

namespace bls_fp_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    obtain ⟨_, _, events, bound, native, _⟩ := paired (c := c.call) (d := c.call) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, run, value, grants⟩ := run_scheduled c env native
    exact ⟨out, events, run, bound, value, grants⟩
  · intro base c d envC envD same profile
    obtain ⟨_, _, events, _, left, right⟩ := paired same
    obtain ⟨outC, runC, _, _⟩ := run_scheduled c envC left
    obtain ⟨outD, runD, _, _⟩ := run_scheduled d envD right
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩

#print axioms equal

end bls_fp_inverse
end Crypto.BlsFpInverse.RISCV64.Standard
