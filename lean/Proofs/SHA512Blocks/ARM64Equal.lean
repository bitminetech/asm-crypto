import Proofs.SHA512Blocks.EthLibCompression
import Proofs.SHA512Blocks.ARM64LoopAdmission
import Proofs.SHA512Blocks.MemoryWriteEncoding
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.KzgFrNeg.ARM64FPCR

namespace Crypto.SHA512Blocks.ARM64

open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn BorrowEnvironment
  observedAccessEvent projection_read64 read8_of_cell caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution localInstruction)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Blocks (readState writeState ethLibBlocks ethLibBlocks_agrees)
open Crypto.SHA512Block.ARM64 (blockProgram hashAddress inputHash digestWord)
open Crypto.SHA512OneShot.ARM64 (LoopInputs blockTraceLength)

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

private def Invocation.owned {base : Word} (call : Invocation base) :=
  scope (addresses call.view) call.args.count (frame call.view) (code call.view) (constants call.view) (link call.view)

open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem regionOffset (r : Region) (valid : r.Valid) (offset j : Nat)
    (fit : offset + j < r.bytes) :
    r.Contains (r.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ fit

private noncomputable def borrowedView {base : Word} (call : Invocation base) : Arm64.State :=
  {call.view with mem := restrictMem call.owned call.view.mem}

private theorem borrowedMemory {base : Word} (call : Invocation base) :
    BlockMemory (borrowedView call) call.args (borrowedView call).mem := by
  let s := call.view
  have stack (i : Fin 80) (j : Nat) (hj : j < 8) :
      (frame s).Contains ((frame s).base + wordOffset i.val + BitVec.ofNat 64 j) :=
    regionOffset _ call.geometry.frameValid _ _ (by change 8 * i.val + j < 640; omega)
  have hash (i : Fin 8) (j : Nat) (hj : j < 8) :
      (addresses s).hashRegion.Contains ((addresses s).hash + wordOffset i.val + BitVec.ofNat 64 j) :=
    regionOffset _ call.geometry.hashValid _ _ (by change 8 * i.val + j < 64; omega)
  have data (offset : Nat) (fit : offset + 8 ≤ 128 * call.args.count.toNat) (j : Nat) (hj : j < 8) :
      ((addresses s).dataRegion call.args.count).Contains
        ((addresses s).data + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) :=
    regionOffset _ call.geometry.dataValid _ _ (by change offset + j < 128 * call.args.count.toNat; omega)
  have table (i : Fin 80) (j : Nat) (hj : j < 8) :
      (constants s).Contains ((constants s).base + wordOffset i.val + BitVec.ofNat 64 j) :=
    regionOffset _ call.geometry.constantsValid _ _ (by change 8 * i.val + j < 640; omega)
  exact ⟨fun i => (restricted_read (fun j hj => Or.inr (Or.inr (stack i j hj)))).trans (call.memory.frameRead i),
    fun i => (restricted_write (fun j hj => Or.inr (stack i j hj))).trans (call.memory.frameWrite i),
    fun i => (restricted_read (fun j hj => Or.inr (Or.inl (hash i j hj)))).trans (call.memory.hashRead i),
    fun i => (restricted_write (fun j hj => Or.inl (hash i j hj))).trans (call.memory.hashWrite i),
    fun i fit => (restricted_read (fun j hj => Or.inl (Or.inl (data i fit j hj)))).trans (call.memory.dataRead i fit),
    fun i => (restricted_read (fun j hj => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (table i j hj))))))).trans
      (call.memory.tableRead i),
    fun i => (restricted_read64 _ _ _).trans (call.memory.tableBytes i),
    fun i => (restricted_read8 _ _ _).trans (call.memory.dataBytes i)⟩

private noncomputable def borrowedCall {base : Word} (call : Invocation base) : Invocation base where
  view := borrowedView call
  args := call.args
  pc := call.pc
  geometry := call.geometry
  encoded := by simpa only [borrowedView, Encoded, restricted_read8] using call.encoded
  memory := borrowedMemory call
  text := by
    apply code_view call.text
    intro i hi
    have size : (blockProgram base).code.length = 932 := by
      change (blockProgram 0).code.length = 932
      decide +kernel
    rw [size] at hi
    change call.owned.protected (base + BitVec.ofNat 64 i)
    have held : call.owned.protected (call.view.pc + BitVec.ofNat 64 i) :=
      Or.inl (Or.inr (Or.inr (Or.inl (caller_region_contains_offset _ call.geometry.codeValid i hi))))
    exact (congrArg (fun p => p + BitVec.ofNat 64 i) call.pc) ▸ held
  countRead := (restricted_read (fun i hi => Or.inl (Or.inr (Or.inl
    (caller_region_contains_offset _ call.geometry.countValid i hi))))).trans call.countRead
  running := call.running
  spAligned := call.spAligned
  spAvailable := call.spAvailable
  returnAligned := call.returnAligned

private def Invocation.target {base : Word} (call : Invocation base) :=
  ethLibBlocks (readState call.args.state) call.args.count.toNat call.args.data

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
      codeList.all localInstruction = true ∧ events.length ≤ 16000 * a.args.count.toNat + 6 ∧
      events.length = blockTraceLength * a.args.count.toNat + 6 := by
  have size : (argumentBlocks a.args).length = (argumentBlocks b.args).length := by
    rw [length_args, length_args, same.count]
  obtain ⟨ops, events, x, y, localOps, cost, steps⟩ := returned_tracePublic _ _ size a.fits a.loopInputs b.loopInputs a.pc b.pc
    a.countRead b.countRead a.text b.text a.running b.running same.state a.countLength b.countLength
  rw [length_args] at x y cost steps
  exact ⟨ops, events, x, y, localOps, cost, steps⟩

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
    rw [result.hash i, initialHash call, Invocation.target, ethLibBlocks_agrees]
    rfl
  · intro p borrowed
    apply result.outside
    · exact caller_outside_delta _ call.geometry.frameValid p
        (fun inside => call.geometry.immutable p borrowed (Or.inr inside))
    · exact caller_outside_delta _ call.geometry.hashValid p
        (fun inside => call.geometry.immutable p borrowed (Or.inl inside))

private def scheduled {base : Word} (call : Invocation base) (env : BorrowEnvironment call.owned (fun _ => True))
    (events : List InstructionObservation) (out : Arm64.State) :=
  ScheduledExecution (blockProgram base) env 0 call.view events out

private theorem liftNative {base : Word} (call : Invocation base)
    (env : BorrowEnvironment call.owned (fun _ => True)) {ops events}
    (path : Replay (blockProgram base) call.view ops events call.output) (forms : ops.all localInstruction = true)
    (owned : ∀ e ∈ events, CallAccess call.owned (observedAccessEvent e)) :
    ∃ out, scheduled call env events out ∧ Result call out := by
  have ref := serialResult call
  obtain ⟨out, run, cpu, cells⟩ := Crypto.KzgFrNeg.ARM64.scheduleOwned path forms env owned 0 call.view rfl (fun _ _ => rfl)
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
    exact (read8_of_cell _ (cells _ (Or.inr (Or.inl inside)))).symm.trans (ref.chaining i)
  · intro p shared
    exact (cells p (Or.inl shared)).symm.trans (ref.shared p shared)

open Crypto.KzgFrNeg.ARM64 (FramedExecution modelStep modelEnvironment framed_schedule)

private def framed {base : Word} (call : Invocation base) (env : BorrowEnvironment call.owned (fun _ => True))
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  scheduled call env events out ∧ ∀ fpcr, FramedExecution (blockProgram base) env modelStep
    (modelEnvironment env) 0 ⟨call.view, fpcr⟩ events ⟨out, fpcr⟩

private theorem scheduled_framed {base : Word} {call : Invocation base} {env events out}
    (ran : scheduled call env events out) : framed call env events out :=
  ⟨ran, fun fpcr => framed_schedule ran fpcr⟩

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
  scheduled := framed
  costed call env _ events out cost := framed call env events out ∧ cost = events.length
  samePublic := Invocation.Public

private theorem replay_same_events {base : Word} {s out out' : Arm64.State} {ops ops' events events'}
    (one : Replay (blockProgram base) s ops events out)
    (two : Replay (blockProgram base) s ops' events' out')
    (size : events.length = events'.length) : events = events' := by
  induction one generalizing out' events' ops' with
  | nil =>
    cases two with
    | nil => rfl
    | step => simp at size
  | @step before _ op _ _ _ site _ _ ih =>
    cases two with
    | nil => simp at size
    | @step _ _ other _ _ _ site' _ tail =>
      have same := Option.some.inj (site.symm.trans site')
      subst other
      exact congrArg (List.cons _) (ih tail (Nat.succ.inj size))

private theorem traceOwnership {base : Word} (call : Invocation base) {ops events}
    (run : Replay (blockProgram base) call.view ops events call.output)
    (size : events.length = blockTraceLength * call.args.count.toNat + 6) :
    ∀ e ∈ events, CallAccess call.owned (observedAccessEvent e) := by
  have same : Invocation.Public call (borrowedCall call) := ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩
  obtain ⟨_, _, first, view, forms, _, steps⟩ := paired same
  rw [replay_same_events run first (size.trans steps.symm)]
  have scope := restricted_scope call.owned call.view.mem
  exact view.borrowed_accesses forms ⟨scope.read, scope.exec, scope.write⟩

private theorem admittedSchedule {base : Word} (call : Invocation base) :
    ∃ ops events, Replay (blockProgram base) call.view ops events call.output ∧
      ops.all localInstruction = true ∧ events.length ≤ 16000 * call.args.count.toNat + 6 ∧
      ∀ e ∈ events, CallAccess call.owned (observedAccessEvent e) := by
  have same : Invocation.Public call call := ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩
  obtain ⟨ops, events, first, _, forms, cost, steps⟩ := paired same
  exact ⟨ops, events, first, forms, cost, traceOwnership call first steps⟩

private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨ops, events, first, forms, cost, owned⟩ := admittedSchedule call
  obtain ⟨out, exe, result⟩ := liftNative call env first forms owned
  refine ⟨out, events, scheduled_framed exe, cost, result, ?_⟩
  intro event present access member
  have found : access = observedAccessEvent event := List.mem_singleton.mp member
  subst access
  exact owned event present

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨ops, events, first, second, forms, _, steps⟩ := paired same
  obtain ⟨outA, x, _⟩ := liftNative a envA first forms (traceOwnership a first steps)
  obtain ⟨outB, y, _⟩ := liftNative b envB second forms (traceOwnership b second (same.count ▸ steps))
  exact ⟨outA, outB, events, events.length, ⟨scheduled_framed x, rfl⟩, ⟨scheduled_framed y, rfl⟩⟩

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
