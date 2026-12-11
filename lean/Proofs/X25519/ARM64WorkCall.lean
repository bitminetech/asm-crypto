import Proofs.X25519.ARM64FieldCalls

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.X25519.Mul.Standard.ARM64 (StackRead StackWrite scratch)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem allWorkLocal (job : Work) : (WorkCode job).all localInstruction = true := by
  cases job <;> simp only [WorkCode] <;> decide +kernel

private theorem serial_work {base : BitVec 64} {before called : Arm64.State} (job : Work)
    (pc : called.pc = base) (live : called.status = .Running)
    (loaded : (WorkImage job base).CodeLoaded called.mem)
    (slots : StackSlots before) (memory : called.mem = before.mem) (sp : called.sp = before.sp)
    (aligned : called.spAligned = true)
    (stack : StackRead called.mem (scratch called) ∧ StackWrite called.mem (scratch called))
    (arguments : (CallPlan.work job).arguments before called) :
    let out := runDecoded (WorkCode job) called
    (∃ events, Replay (WorkImage job base) called (WorkCode job) events out) ∧
      WorkEffect job before called out ∧ RegisterFrame nativeSaved called out := by
  cases job with
  | add => exact add_call pc live loaded slots memory sp arguments
  | sub => exact sub_call pc live loaded slots memory sp arguments
  | mul => exact mul_call pc live loaded slots memory sp aligned stack arguments
  | scale => exact scale_call pc live loaded slots memory sp arguments

private theorem keepArguments (job : Work) {before ready next : Arm64.State}
    (prepared : (CallPlan.work job).arguments before ready)
    (x0 : next.readReg64 .x0 = ready.readReg64 .x0)
    (x1 : next.readReg64 .x1 = ready.readReg64 .x1)
    (x2 : next.readReg64 .x2 = ready.readReg64 .x2) :
    (CallPlan.work job).arguments before next := by
  cases job <;> simpa only [CallPlan.arguments, x0, x1, x2] using prepared

structure InvokedWork (base : BitVec 64) (i : Fin 24) (job : Work) (before out : Arm64.State) : Prop where
  call : planAt i = .work job
  lowered : ∃ ready events, Replay (image base) before (planAt i).prepare events ready ∧
    Replay (image base) ready [callInstr i] [instructionObservation (callInstr i) ready] (callee i ready) ∧
    (∃ body, Replay (WorkImage job (base + BitVec.ofNat 64 (routineOffset (.work job : CallPlan).routine)))
      (callee i ready) (WorkCode job) body out) ∧
    WorkEffect job before (callee i ready) out ∧ RegisterFrame nativeSaved (callee i ready) out
  returned : out.pc = base + BitVec.ofNat 64 (siteAt i) + 4
  running : out.status = .Running

theorem invoke_work {base : BitVec 64} {s : Arm64.State} (i : Fin 24) (job : Work)
    (plan : planAt i = .work job)
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i))
    (live : s.status = .Running) (top : (image base).CodeLoaded s.mem)
    (linked : (WorkImage job (base + BitVec.ofNat 64 (routineOffset (.work job : CallPlan).routine))).CodeLoaded s.mem)
    (slots : StackSlots s) (aligned : s.spAligned = true)
    (stack : StackRead s.mem (scratch s) ∧ StackWrite s.mem (scratch s)) :
    ∃ out, InvokedWork base i job s out := by
  let ready := runDecoded (planAt i).prepare s
  let entered := callee i ready
  let target := base + BitVec.ofNat 64 (routineOffset (.work job : CallPlan).routine)
  let out := runDecoded (WorkCode job) entered
  obtain ⟨entryObs, entry, arg, position⟩ := prepared_replay i pc top live
  obtain ⟨_, prepSP, prepMem, prepStatus, _⟩ := (planAt i).prepare_effect s
  obtain ⟨ret, a0, a1, a2, enteredSP, enteredMem, enteredStatus⟩ := callee_registers i ready
  have link := call_replay i position (prepMem.symm ▸ top) (prepStatus.trans live)
  have destPC : entered.pc = target := by
    have exactPC := call_target position
    change entered.pc = _ at exactPC
    rw [plan] at exactPC
    exact exactPC
  have enteredLive := enteredStatus.trans (prepStatus.trans live)
  have enteredCells := enteredMem.trans prepMem
  have stackPointer := enteredSP.trans prepSP
  have aligned' : entered.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [stackPointer]
    exact aligned
  have usable : StackRead entered.mem (scratch entered) ∧ StackWrite entered.mem (scratch entered) := by
    rw [scratch, stackPointer, enteredCells]
    exact stack
  have beforeArgs : (CallPlan.work job).arguments s ready := by
    have prepared : (planAt i).arguments s ready := arg
    rwa [plan] at prepared
  obtain ⟨body, effect, regs⟩ := serial_work job destPC enteredLive (enteredCells.symm ▸ linked)
    slots enteredCells stackPointer aligned' usable (keepArguments job beforeArgs a0 a1 a2)
  have returns : out.pc = base + BitVec.ofNat 64 (siteAt i) + 4 :=
    effect.pc.trans (ret.trans (congrArg (· + 4) position))
  exact ⟨out, plan, ⟨ready, entryObs, entry, link, body, effect, regs⟩, returns, effect.live.trans enteredLive⟩

end Crypto.X25519.Ladder.ARM64
