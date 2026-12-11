import Proofs.SHA512Final.RISCV64ResultState
import Proofs.SHA512Final.RISCV64PublicTail
import Proofs.HMACSHA256.BorrowedNative
import Proofs.SHA512Blocks.RISCV64Ambient

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_read8 restricted_read64)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction PermittedNativeTrace)
open Crypto.Reference.SHA512Final (Input digestState)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.SHA512OneShot (blockFromBytes)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (imageRegion base).Contains p
  exclusive p := (context s).Contains p ∨ (digest s).Contains p ∨ (stackRegion s).Contains p

structure Invocation (base : Addr) where
  view : CPU
  input : Input
  entry : DigestEntry base view input
  initial : ChainLoaded view input
  tail : TailLoaded view input
  returnEven : (view.reg 1#5).toNat % 2 = 0
  actual : CPU
  projected : BorrowAgreement (scope base view).protected view
    (Crypto.BlsFpSqrt.ARM64.Restricted.view (scope base view) actual)
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine actual
  rights : ScopedPermissions (scope base view) view.mem

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.view).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base call.view) (event tick state)

structure SerialResult (s out : CPU) (input : Input) : Prop where
  abi : CallABIResult s out
  digest : ∀ i : Fin 64, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
    (digestState input).bytes[i.val].toBitVec
  chain : ∀ i : Fin 8, out.mem.read64 (hashAddr s i) = (digestState input).words.get i
  count : out.mem.read64 (s.reg 10#5 + 64#64) = input.count
  finalBuffer : blockFromBytes out.mem (s.reg 10#5 + 72#64) = lastPadBlock (paddingWitness input)

set_option maxRecDepth 16384 in
theorem serial_result {base : Addr} (call : Invocation base) :
    SerialResult call.view (done call.view call.input) call.input :=
  ⟨final_abi call.entry (scope base call.view) call.rights call.returnEven,
    final_bytes call.entry (scope base call.view) call.rights call.initial call.tail,
    final_chain call.entry (scope base call.view) call.rights call.initial call.tail,
    final_count call.entry (scope base call.view) call.rights,
    final_buffer call.entry (scope base call.view) call.rights call.tail⟩

private theorem allowed {P : Addr → Prop} {s out events} (path : BorrowedSailTrace P s events out) :
    PermittedNativeTrace s events out := by
  induction path with
  | nil => exact .nil _
  | step one rest ih => exact .step _ one.permitted.permitted ih

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  functional : SerialResult call.view out call.input
  shared : ∀ p, (scope base call.view).shared p → out.mem.cells p = call.actual.mem.cells p

private def scheduled {base : Addr} (call : Invocation base) (env : call.Env)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    call.machine call.actual events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next

set_option maxRecDepth 16384 in
private theorem liftNative {base : Addr} (call : Invocation base) (env : call.Env)
    {serial : CPU} {events} (path : BorrowedSailTrace (scope base call.view).protected call.view events serial)
    (reference : SerialResult call.view serial call.input) :
    ∃ out, scheduled call env events out ∧ Result call out := by
  obtain ⟨next, out, run, state, same, system, sharedFrame⟩ :=
    path.scheduleAmbient env.schedule 0 call.actual call.projected call.machine call.board call.agreement
  have regs (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r := by
    unfold CPU.reg
    rw [same.registers]
    rfl
  refine ⟨out, ⟨next, run, state, system⟩,
    ⟨⟨⟨(regs _).trans reference.abi.stack, same.pc.symm.trans reference.abi.returns,
      (regs _).trans reference.abi.status, fun i => (regs _).trans (reference.abi.saved i)⟩, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro i
    let p := call.view.reg 11#5 + BitVec.ofNat 64 i.val
    have within : (digest call.view).Contains p := caller_region_contains_offset _ call.entry.digestValid _ i.isLt
    rw [← restricted_read8 (scope base call.view) out.mem p]
    exact (read8_of_cell p (same.memory p (.inr (.inr (.inl within)))).symm).trans (reference.digest i)
  · intro i
    refine Eq.trans ?_ (reference.chain i)
    rw [← restricted_read64 (scope base call.view) out.mem _]
    apply read64_eq_of_cells
    intro j
    exact (same.memory _ (.inr (.inl (hash_cell_in_context call.entry.toMarkerEntry i j)))).symm
  · refine Eq.trans ?_ reference.count
    rw [← restricted_read64 (scope base call.view) out.mem _]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ call.entry.contextValid _
      (by change 64 + j.val < 200; have := j.isLt; omega))))).symm
  · refine Eq.trans ?_ reference.finalBuffer
    apply blockFromBytes_congr
    intro j fit
    rw [← restricted_read8 (scope base call.view) out.mem]
    apply read8_of_cell
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ call.entry.contextValid _
      (by change 72 + j < 200; omega))))).symm
  · intro p held
    apply sharedFrame p held
    rintro (ctx | digest | frame)
    · exact call.entry.stateImage p ⟨ctx, held⟩
    · exact call.entry.digestImage p ⟨digest, held⟩
    · exact call.entry.stackImage p ⟨frame, held⟩

private theorem liftTrace {base : Addr} (call : Invocation base) (env : call.Env)
    {serial : CPU} {events} (path : BorrowedSailTrace (scope base call.view).protected call.view events serial) :
    ∃ out, scheduled call env events out := by
  obtain ⟨next, out, run, state, _, system, _⟩ :=
    path.scheduleAmbient env.schedule 0 call.actual call.projected call.machine call.board call.agreement
  exact ⟨out, next, run, state, system⟩

theorem physicalABI {base : Addr} {call : Invocation base} {out : CPU}
    (result : Result call out) : CallABIResult call.actual out := by
  have agree (r : Crypto.RISCV64.Reg) : call.view.reg r = call.actual.reg r := by
    unfold CPU.reg
    rw [call.projected.registers]
    rfl
  exact ⟨result.functional.abi.stack.trans (agree _),
    result.functional.abi.returns.trans (agree _), result.functional.abi.status,
    fun i => (result.functional.abi.saved i).trans (agree _)⟩

theorem serial_frame {base : Addr} (call : Invocation base) {events out}
    (run : BorrowedSailTrace (scope base call.view).protected call.view events out)
    (p : Addr) (outside : ¬(scope base call.view).exclusive p) :
    out.mem.cells p = call.view.mem.cells p := by
  apply (allowed run).readOnly
  cases write : ((call.view.mem.perm p).w && !(call.view.mem.perm p).x)
  · rfl
  · exact (outside (call.rights.write p write)).elim


def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.view
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => 40500
  scheduled := scheduled
  costed := fun call env _ events out cost => scheduled call env events out ∧ cost = events.length
  samePublic := fun a b => PublicEntry a.view b.view a.input b.input

set_option maxRecDepth 16384 in
private theorem complete : specification.Complete := by
  intro base call env
  have same : PublicEntry call.view call.view call.input call.input := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, trace, _, count⟩ := final_matched call.entry call.entry call.rights call.rights same
  obtain ⟨out, run, result⟩ := liftNative call env trace (serial_result call)
  refine ⟨out, events, run, count, result, ?_⟩
  intro e found access member
  have mapped : access ∈ e.map memoryEvent := member
  obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp mapped
  exact trace.accesses call.rights e found native inStep

set_option maxRecDepth 16384 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, _⟩ := final_matched a.entry b.entry a.rights b.rights same
  obtain ⟨outA, runA⟩ := liftTrace a envA left
  obtain ⟨outB, runB⟩ := liftTrace b envB right
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512_final

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512_final

end Crypto.SHA512Final.RISCV64
