import Proofs.SHA512Blocks.ARM64LoopAdmission
import Proofs.SHA512Blocks.MemoryWriteEncoding
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Blocks.ARM64

open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn BorrowEnvironment
  observedAccessEvent projection_read64 read8_of_cell caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution localInstruction)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Blocks (readState writeState sha512Blocks)
open Crypto.SHA512Block.ARM64 (blockProgram hashAddress inputHash digestWord)
open Crypto.SHA512OneShot.ARM64 (LoopInputs)

structure Invocation (base : Word) where
  view : Arm64.State
  args : Arguments
  pc : view.pc = base
  geometry : EntryMemory (addresses view) args.count (frame view) (code view) (constants view) (link view)
  encoded : Encoded view.mem.read8 (addresses view) args
  memory : BlockMemory view args view.mem
  text : (blockProgram base).CodeLoaded view.mem
  countRead : view.mem.canRead (view.readReg64 .x2) 8 = true
  running : view.status = .Running
  spAligned : view.sp.toNat % 16 = 0
  spAvailable : 640 ≤ view.sp.toNat
  returnAligned : (view.readReg64 .lr).toNat % 4 = 0
  permissions : ScopedPermissions
    (scope (addresses view) args.count (frame view) (code view) (constants view) (link view)) view.mem

private def Invocation.owned {base : Word} (call : Invocation base) :=
  scope (addresses call.view) call.args.count (frame call.view) (code call.view) (constants call.view) (link call.view)

private def Invocation.target {base : Word} (call : Invocation base) :=
  (sha512Blocks (readState call.args.state) call.args.data.toArray call.args.count.toNat).2

private def Invocation.output {base : Word} (call : Invocation base) :=
  returned call.view call.args.count.toNat

private theorem Invocation.count {base : Word} (call : Invocation base) : countValue call.view = call.args.count :=
  count_read64 _ _ _ call.encoded.2.2

private theorem Invocation.fits {base : Word} (call : Invocation base) : (argumentBlocks call.args).length < 2 ^ 64 := by
  rw [length_args]
  exact call.args.count.isLt

private theorem Invocation.loopInputs {base : Word} (call : Invocation base) :
    LoopInputs (argumentBlocks call.args) (prepared call.view) := by
  apply loopInputs_fromMemory call.view call.args call.geometry call.memory
  · rw [call.pc]; exact call.text
  · exact call.countRead
  · exact call.count
  · exact call.running

private theorem Invocation.countLength {base : Word} (call : Invocation base) :
    countValue call.view = BitVec.ofNat 64 (argumentBlocks call.args).length := by
  rw [call.count, length_args, BitVec.ofNat_toNat, BitVec.setWidth_eq]

structure Invocation.Public {base : Word} (a b : Invocation base) : Prop where
  state : PubliclyAgrees a.view b.view
  count : a.args.count = b.args.count

private theorem paired {base : Word} {a b : Invocation base} (same : Invocation.Public a b) :
    ∃ codeList events,
      Replay (blockProgram base) a.view codeList events a.output ∧
      Replay (blockProgram base) b.view codeList events b.output ∧
      codeList.all localInstruction = true ∧ events.length ≤ 16000 * a.args.count.toNat + 6 := by
  have size : (argumentBlocks a.args).length = (argumentBlocks b.args).length := by
    rw [length_args, length_args, same.count]
  obtain ⟨ops, events, x, y, localOps, cost⟩ := returned_tracePublic _ _ size a.fits a.loopInputs b.loopInputs a.pc b.pc
    a.countRead b.countRead a.text b.text a.running b.running same.state a.countLength b.countLength
  rw [length_args] at x y cost
  exact ⟨ops, events, x, y, localOps, cost⟩

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  stack : out.sp = call.view.sp
  cursor : out.pc = call.view.readReg64 .lr
  status : out.readReg64 .x0 = 0#64
  running : out.status = .Running
  saved : ∀ n : BitVec 5, nativeSaved n.toNat = true → out.readReg64 (.gpr n) = call.view.readReg64 (.gpr n)
  vectors : out.vregs = call.view.vregs
  fpsr : out.fpsr = call.view.fpsr
  threadPointer : out.tpidrEl0 = call.view.tpidrEl0
  chaining : ∀ i : Fin 64,
    out.mem.read8 (hashAddress call.view + BitVec.ofNat 64 i.val) = (writeState call.target)[i.val].toBitVec
  shared : ∀ p, call.owned.shared p → out.mem.cells p = call.view.mem.cells p

private theorem initialHash {base : Word} (call : Invocation base) : inputHash call.view = readState call.args.state := by
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro k fit
  let i : Fin 8 := ⟨k, fit⟩
  change (inputHash call.view).words.get i = (readState call.args.state).words.get i
  rw [state_read64 _ _ _ call.encoded.1]
  rcases i with ⟨i, h⟩
  interval_cases i <;> rfl

set_option maxRecDepth 8192 in
private theorem serialResult {base : Word} (call : Invocation base) : Result call call.output := by
  have result : CompressionResult call.view call.output (argumentBlocks call.args) := by
    have done := returned_result call.view (argumentBlocks call.args) call.countRead call.countLength call.loopInputs
    rw [show (argumentBlocks call.args).length = _ from length_args call.args] at done
    exact done
  refine ⟨result.stack, result.returns, result.status, result.running.trans call.running, result.registers.regs, result.registers.vectors,
    result.registers.fpsr, result.registers.threadPointer, ?_, ?_⟩
  · apply state_writeBytes _ _ call.target
    intro i
    rw [result.hash i, initialHash call]
    rfl
  · intro p borrowed
    apply result.outside
    · exact caller_outside_delta _ call.geometry.frameValid p
        (fun inside => call.geometry.immutable p borrowed (.inr inside))
    · exact caller_outside_delta _ call.geometry.hashValid p
        (fun inside => call.geometry.immutable p borrowed (.inl inside))

private def scheduled {base : Word} (call : Invocation base) (env : BorrowEnvironment call.owned (fun _ => True))
    (events : List InstructionObservation) (out : Arm64.State) :=
  ScheduledExecution (blockProgram base) env 0 call.view events out

private theorem liftNative {base : Word} (call : Invocation base)
    (env : BorrowEnvironment call.owned (fun _ => True)) {ops events}
    (path : Replay (blockProgram base) call.view ops events call.output) (forms : ops.all localInstruction = true) :
    ∃ out, scheduled call env events out ∧ Result call out := by
  have ref := serialResult call
  obtain ⟨out, run, cpu, cells⟩ := path.scheduled forms env call.permissions 0 call.view rfl (fun _ _ => rfl)
  have regs (r : Arm64.Reg) : out.readReg64 r = call.output.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun v => v.readReg64 r) cpu.symm
  refine ⟨out, run, ⟨(congrArg Arm64.State.sp cpu).symm.trans ref.stack,
    (congrArg Arm64.State.pc cpu).symm.trans ref.cursor, (regs _).trans ref.status,
    (congrArg Arm64.State.status cpu).symm.trans ref.running, fun n h => (regs _).trans (ref.saved n h),
    (congrArg Arm64.State.vregs cpu).symm.trans ref.vectors,
    (congrArg Arm64.State.fpsr cpu).symm.trans ref.fpsr,
    (congrArg Arm64.State.tpidrEl0 cpu).symm.trans ref.threadPointer, ?_, ?_⟩⟩
  · intro i
    have inside : (addresses call.view).hashRegion.Contains (hashAddress call.view + BitVec.ofNat 64 i.val) :=
      caller_region_contains_offset _ call.geometry.hashValid i.val i.isLt
    exact (read8_of_cell _ (cells _ (.inr (.inl inside)))).symm.trans (ref.chaining i)
  · intro p shared
    exact (cells p (.inl shared)).symm.trans (ref.shared p shared)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment call := BorrowEnvironment call.owned (fun _ => True)
  Profile := fun _ => Unit
  scope := Invocation.owned
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound call := 16000 * call.args.count.toNat + 6
  scheduled := scheduled
  costed call env _ events out cost := scheduled call env events out ∧ cost = events.length
  samePublic := Invocation.Public

private theorem complete : specification.Complete := by
  intro base call env
  have same : Invocation.Public call call := ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩
  obtain ⟨ops, events, first, _, forms, cost⟩ := paired same
  obtain ⟨out, exe, result⟩ := liftNative call env first forms
  refine ⟨out, events, exe, cost, result, ?_⟩
  intro event present access member
  have found : access = observedAccessEvent event := List.mem_singleton.mp member
  subst access
  exact first.borrowed_accesses forms call.permissions event present

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨ops, events, first, second, forms, _⟩ := paired same
  obtain ⟨outA, x, _⟩ := liftNative a envA first forms
  obtain ⟨outB, y, _⟩ := liftNative b envB second forms
  exact ⟨outA, outB, events, events.length, ⟨x, rfl⟩, ⟨y, rfl⟩⟩

namespace sha512Blocks

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512Blocks
end Crypto.SHA512Blocks.ARM64

namespace Crypto.SHA512Blocks.ARM64.sha512_blocks

abbrev requirements := sha512Blocks.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := sha512Blocks.equal

end Crypto.SHA512Blocks.ARM64.sha512_blocks
