import Proofs.SHA512Final.ARM64PublicTail
import Proofs.SHA512Final.ARM64ResultState
import Proofs.SHA512Blocks.ARM64OrdinaryResult

namespace Crypto.SHA512Final.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation BorrowEnvironment CPUProjection
  projection_read64 caller_region_contains_offset read8_of_cell SameCellsOn)
open Crypto.ARM64.Imported (observedAccessEvent runDecoded instructionObservation GlobalTail)
open Crypto.Ed25519.PublicKey.ARM64 (linkedInstruction)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedSchedule)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input finalize digestState)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.SHA512OneShot (blockFromBytes)
open Crypto.SHA512Block.ARM64 (SeedRoutine finalReturning)
open Crypto.SHA512Blocks.ARM64.Caller (finalDone finalOutput OrdinaryABI)

structure Invocation (base : Word) where
  view : Arm64.State
  actual : Arm64.State
  projected : CPUProjection view = CPUProjection actual
  protectedCells : SameCellsOn (scope base view).protected view.mem actual.mem
  input : Input
  entry : OutputEntry base view input
  tail : TailLoaded view input
  chain : ChainLoaded view input
  returnAligned : (view.readReg64 .lr).toNat % 4 = 0

def Invocation.owned {base : Word} (call : Invocation base) := scope base call.view
def Invocation.env {base : Word} (call : Invocation base) := BorrowEnvironment call.owned (fun _ => True)
def Invocation.out {base : Word} (call : Invocation base) := finalDone call.view call.input.count

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  digest : ∀ i : Fin 64,
    out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) = ((finalize call.input).2.2.get i).toBitVec
  chain : ∀ i : Fin 8,
    out.mem.read64 (call.view.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) = (digestState call.input).words.get i
  count : out.mem.read64 (call.view.readReg64 .x0 + 64#64) = call.input.count
  finalBuffer : blockFromBytes out.mem (call.view.readReg64 .x0 + 72#64) =
    lastPadBlock (paddingWitness call.input)
  abi : OrdinaryABI call.view out
  shared : ∀ p, call.owned.shared p → out.mem.cells p = call.actual.mem.cells p

private theorem zeroAfterRestore (s : Arm64.State) :
    (runDecoded SeedRoutine.finalize.restore (finalReturning s)).readReg64 .x0 = 0#64 := by
  have still := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    SeedRoutine.finalize.restore (finalReturning s) (by decide +kernel)
  exact (still.regs 0#5 (by decide)).trans (show (finalReturning s).readReg64 .x0 = 0#64 from rfl)

set_option maxRecDepth 8192 in
private theorem serialABI {base : Word} (call : Invocation base) : OrdinaryABI call.view call.out := by
  have frame := (final_native call.entry call.tail).2
  exact ⟨frame.stack, frame.returns, frame.registers, zeroAfterRestore (finalOutput call.view call.input.count),
    frame.status.trans call.entry.live⟩

private theorem scheduledABI {s t u : Arm64.State} (before : OrdinaryABI s t) (cpu : CPUProjection t = CPUProjection u) :
    OrdinaryABI s u := by
  have regs (r : Arm64.Reg) : t.readReg64 r = u.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun v => v.readReg64 r) cpu
  exact ⟨(congrArg Arm64.State.sp cpu).symm.trans before.stack,
    (congrArg Arm64.State.pc cpu).symm.trans before.returnPC,
    fun i => (regs _).symm.trans (before.saved i),
    (regs _).symm.trans before.status, (congrArg Arm64.State.status cpu).symm.trans before.live⟩

private theorem sharedOutside {base : Word} (call : Invocation base) (p : Word)
    (image : call.owned.shared p) : ¬call.owned.exclusive p := by
  rintro (ctx | digest | stack)
  · exact call.entry.stateImage p ⟨ctx, image⟩
  · exact call.entry.digestImage p ⟨digest, image⟩
  · exact call.entry.stackImage p ⟨stack, image⟩

private theorem transferDigest {base : Word} (call : Invocation base) {out : Arm64.State}
    (cells : Crypto.ARM64.Imported.SameCellsOn call.owned.protected call.out.mem out.mem) (i : Fin 64) :
    out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) = ((finalize call.input).2.2.get i).toBitVec := by
  let p := call.view.readReg64 .x1 + BitVec.ofNat 64 i.val
  have inside : (digestRegion call.view).Contains p := caller_region_contains_offset _ call.entry.digestValid _ i.isLt
  have byte := read8_of_cell p (cells p (.inr (.inr (.inl inside))))
  exact byte.symm.trans (final_digest call.entry call.tail call.chain i)

private theorem transferChain {base : Word} (call : Invocation base) {out : Arm64.State}
    (cells : Crypto.ARM64.Imported.SameCellsOn call.owned.protected call.out.mem out.mem) (i : Fin 8) :
    out.mem.read64 (call.view.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) = (digestState call.input).words.get i := by
  refine Eq.trans ?_ (final_chain call.entry call.tail call.chain i)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := call.view.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val + j.val)
  have inside : (stateRegion call.view).Contains p := caller_region_contains_offset _ call.entry.stateValid _
    (by change 8 * i.val + j.val < 200; have := i.isLt; have := j.isLt; omega)
  exact (cells p (.inr (.inl inside))).symm

private theorem transferCount {base : Word} (call : Invocation base) {out : Arm64.State}
    (cells : SameCellsOn call.owned.protected call.out.mem out.mem) :
    out.mem.read64 (call.view.readReg64 .x0 + 64#64) = call.input.count := by
  refine Eq.trans ?_ (final_count call.entry call.tail)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  exact (cells _ (.inr (.inl (caller_region_contains_offset _ call.entry.stateValid _
    (by change 64 + j.val < 200; have := j.isLt; omega))))).symm

private theorem transferBuffer {base : Word} (call : Invocation base) {out : Arm64.State}
    (cells : SameCellsOn call.owned.protected call.out.mem out.mem) :
    blockFromBytes out.mem (call.view.readReg64 .x0 + 72#64) = lastPadBlock (paddingWitness call.input) := by
  refine Eq.trans ?_ (final_buffer call.entry call.tail)
  apply blockFromBytes_congr
  intro j fit
  apply read8_of_cell
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
  exact (cells _ (.inr (.inl (caller_region_contains_offset _ call.entry.stateValid _
    (by change 72 + j < 200; omega))))).symm

theorem scheduled_final {base : Word} (call : Invocation base) (env : call.env) {events}
    (path : LinkedReplay call.view events call.out) :
    ∃ out, LinkedSchedule env 0 call.actual events out ∧ Result call out := by
  obtain ⟨out, run, cpu, cells⟩ :=
    path.scheduled env call.entry.permissions 0 call.actual call.projected call.protectedCells
  exact ⟨out, run, ⟨transferDigest call cells, transferChain call cells, transferCount call cells, transferBuffer call cells,
    scheduledABI (serialABI call) cpu, fun p shared =>
      (cells p (.inl shared)).symm.trans
        ((path.frame_outside_exclusive call.entry.permissions p (sharedOutside call p shared)).trans
          (call.protectedCells p (.inl shared)))⟩⟩

structure MachineState where
  cpu : Arm64.State
  fpcr : BitVec 32

inductive FramedSchedule {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → MachineState → List InstructionObservation → MachineState → Prop where
  | nil (tick : Nat) (s : MachineState) : FramedSchedule env tick s [] s
  | step {tick : Nat} {s out : MachineState} {i : Arm64.Instr} {image : Arm64.Program}
      {rest : List InstructionObservation} :
      linkedInstruction i = true →
      (env.advance tick s.cpu).status = .Running →
      image.fetch (env.advance tick s.cpu).pc = some i →
      image.fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some i →
      GlobalTail (execute i (env.advance tick s.cpu)) = GlobalTail (env.advance tick s.cpu) →
      ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick s.cpu))) (env.event tick s.cpu) →
      FramedSchedule env (tick + 1) ⟨execute i (env.advance tick s.cpu), s.fpcr⟩ rest out →
      FramedSchedule env tick s (instructionObservation i (env.advance tick s.cpu) :: rest) out

theorem framed_schedule {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s events out} (run : LinkedSchedule env tick s events out) (fpcr : BitVec 32) :
    FramedSchedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step form live decoded fetched globals safe tail ih => exact .step form live decoded fetched globals safe ih

theorem FramedSchedule.preservesFPCR {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s events out} (run : FramedSchedule env tick s events out) : out.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ ih => exact ih


theorem physicalABI {base : Word} {call : Invocation base} {out : Arm64.State}
    (result : Result call out) : OrdinaryABI call.actual out := by
  have agree (r : Arm64.Reg) : call.view.readReg64 r = call.actual.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun s => s.readReg64 r) call.projected
  have stack := congrArg Arm64.State.sp call.projected
  exact ⟨result.abi.stack.trans stack,
    result.abi.returnPC.trans (agree .lr), fun i => (result.abi.saved i).trans (agree _),
    result.abi.status, result.abi.live⟩

theorem serial_frame {base : Word} (call : Invocation base) {events out}
    (run : LinkedReplay call.view events out) (p : Word) (outside : ¬call.owned.exclusive p) :
    out.mem.cells p = call.view.mem.cells p :=
  run.frame_outside_exclusive call.entry.permissions p outside


def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := Invocation.owned
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 33100
  scheduled := fun call env events out =>
    ∀ fpcr, FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩
  costed := fun call env _ events out units => (∀ fpcr, FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩) ∧ units = events.length
  samePublic := fun a b => PublicAgreement a.view b.view a.input b.input

private theorem complete : specification.Complete := by
  intro base call env
  have refl : PublicAgreement call.view call.view call.input call.input := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, native, _, bound⟩ := public_trace call.entry call.entry call.tail call.tail refl
  obtain ⟨out, run, result⟩ := scheduled_final call env native
  refine ⟨out, events, framed_schedule run, bound, result, ?_⟩
  intro event present access member
  exact (List.mem_singleton.mp member).symm ▸ native.borrowed_accesses call.entry.permissions event present

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, first, second, _⟩ := public_trace a.entry b.entry a.tail b.tail same
  obtain ⟨outA, runA, _⟩ := scheduled_final a envA first
  obtain ⟨outB, runB, _⟩ := scheduled_final b envB second
  exact ⟨outA, outB, events, events.length, ⟨framed_schedule runA, rfl⟩, ⟨framed_schedule runB, rfl⟩⟩

namespace sha512_final

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512_final

end Crypto.SHA512Final.ARM64
