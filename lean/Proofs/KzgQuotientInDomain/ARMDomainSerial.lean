import Proofs.KzgDomain.Qualified.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.KzgCellIndices.ARM64 (replay_observations)

private theorem Invocation.grantAt {base : Address} (call : Invocation base) (r : Arm64.Reg)
    (input : r ∈ [Arm64.Reg.x1, Arm64.Reg.x2]) :
    call.cpu.mem.canRead (call.cpu.readReg64 r) 8 = true := by
  have grant := caller_region_read _ _ (call.inputValid r input) (call.inputRead r input) 0 8 (by change 8 ≤ 8; omega)
  simpa [inputRegion] using grant

theorem quotient_replays {base : Address} (call : Invocation base) :
    ∃ (first body : List InstructionObservation) (serial : Arm64.State),
      Replay (image base) call.cpu prepareInputs first (entered call.cpu) ∧
      Replay (image base) (entered call.cpu) (invocationCode call.bits call.stride) body serial ∧
      SerialResult call.bits call.stride (entered call.cpu) serial ∧
      first ++ body = physicalTrace call := by
  have n := call.grantAt .x1 (by simp)
  have stride := call.grantAt .x2 (by simp)
  obtain ⟨first, enterPath⟩ := enter_replay call.cpu call.pc call.live call.imageLoaded n stride
  obtain ⟨state, order, bytes, link⟩ := enter_registers call.cpu
  have index : (entered call.cpu).pc = base + 8 := by rw [entered, call.pc]; rfl
  have live : (entered call.cpu).status = .Running := call.live
  have localGrants : arenaGrants ((entered call.cpu).readReg64 .x0) call.bits call.stride
      (entered call.cpu).mem := by rw [state]; exact call.grants
  obtain ⟨body, replay⟩ := invocation_replay call.bits call.stride (entered call.cpu) index
    call.imageLoaded live call.bitsPositive call.bitsFit call.multiple call.extentFits
    (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants
  have effect := serial_call call.bits call.stride (entered call.cpu)
    call.bitsPositive call.bitsFit call.multiple call.extentFits
    (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants
  refine ⟨first, body, _, enterPath, replay, effect, ?_⟩
  rw [replay_observations enterPath, enter_trace call.cpu n stride, replay_observations replay,
    invocation_observes call.bits call.stride (entered call.cpu) live call.bitsPositive call.bitsFit
      call.multiple call.extentFits (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants,
    state, link]
  rfl

end Crypto.KzgBitReversal.ARM64

namespace Crypto.Kzg.QuotientInDomain.ARM64.DomainSerial
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule Operation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.KzgBitReversal.ARM64 (FramedExecution allowed_cases)
open Crypto.Kzg.Domain.Qualified.ARM64

def stationary (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem stationary_serial {Kind : Type} {images : Kind → Arm64.Program}
    {scope : BorrowScope} {tick : Nat} {s t : State} {seen : List InstructionObservation}
    (run : LinkedSchedule images (stationary scope) tick s seen t)
    (running : t.status = .Running) : LinkedExecution images s seen t := by
  induction run with
  | nil => exact .nil _ running
  | step allowed live site fetch _ _ _ ih => exact .step allowed live site fetch (ih running)


private theorem lockstep {base : Address} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} (idle : ∀ i s, env.advance i s = s)
    {a b : Crypto.ARM64.CallFrame.State} {tick : Nat} {es : List InstructionObservation}
    (h : FramedExecution (imageAt base .reversal) env tick a es b)
    {code : List Arm64.Instr} {out : State}
    (path : Replay (imageAt base .reversal) a.cpu code es out) :
    LinkedExecution (imageAt base) a.cpu es b.cpu := by
  induction h generalizing code with
  | nil => cases path with | nil _ live => exact .nil _ live
  | @step n u v op rest allowed running fetched global safe tail ih =>
    rw [idle] at path ⊢
    generalize eqev : instructionObservation op u.cpu = ev at path ⊢
    cases path with
    | @step initial final i ops trace ready site memory later =>
      rw [idle] at fetched
      have eq := Option.some.inj (fetched.symm.trans memory)
      subst i
      have form : Operation op := by
        rcases allowed_cases allowed with ok | rfl
        · exact .localStep ok
        · exact .pure (.variableShiftRight64 _ _ _)
      rw [idle] at ih
      have next := ih later
      exact @LinkedExecution.step Code (imageAt base) u.cpu v.cpu op .reversal rest form ready site memory next

theorem reversal_serial {base : Address} {s mid actual out : State} {c : Invocation base s}
    {tick : Nat} {before es : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c (stationary _) tick before actual}
    {fpcr : BitVec 32} (run : ReversalRun wrapper fpcr es out) :
    LinkedExecution (imageAt base) actual es out := by
  obtain ⟨_,_,_,first,last,_,obs⟩ := Crypto.KzgBitReversal.ARM64.quotient_replays run.admission.call
  have path := first.append last
  rw [obs,← run.observations,run.admission.cpu] at path
  exact lockstep (base := base) (fun _ _ => rfl) run.scheduled path


private theorem first_live {base : Address} {s t : State} {es : List InstructionObservation}
    (p : LinkedExecution (imageAt base) s es t) : s.status = .Running := by
  cases p with
  | nil _ h => exact h
  | step _ h _ _ _ => exact h

def idle {base : Address} (c : Call base) : Ambient c := ⟨stationary _,0⟩

theorem native {base : Address} {c : Call base} {es : List InstructionObservation} {out : State}
    (run : Scheduled c (idle c) es out) : LinkedExecution (imageAt base) c.cpu es out := by
  cases run with
  | phases first root wrapper reverse last =>
    have e := stationary_serial last.scheduled last.live
    have d := reversal_serial reverse
    have b := stationary_serial root.scheduled root.live
    have a := stationary_serial first.scheduled (first_live b)
    have z := stationary_serial wrapper.run (first_live d)
    exact (((a.append b).append z).append d).append e

private theorem stable {base : Address} {s t : State} {es : List InstructionObservation}
    (p : LinkedExecution (imageAt base) s es t) (q : Address)
    (outside : ∀ e ∈ es, ¬(observedAccessEvent e).writes q) : t.mem.cells q = s.mem.cells q := by
  induction p with
  | nil => rfl
  | step form _ _ _ _ ih =>
    exact (ih (fun e he => outside e (List.mem_cons_of_mem _ he))).trans
      (operation_frame form _ _ (outside _ List.mem_cons_self))

theorem frame {base : Address} {c : Call base} {es : List InstructionObservation} {out : State}
    (run : Scheduled c (idle c) es out) (q : Address)
    (away : ¬(scope base c.cpu).exclusive q) : out.mem.cells q = c.cpu.mem.cells q :=
  stable (native run) q fun e hit h => away ((run.safe.2.2 e hit).2.1 q h)

end Crypto.Kzg.QuotientInDomain.ARM64.DomainSerial
