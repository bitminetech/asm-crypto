import Proofs.SHA512Blocks.X86OrdinaryNativeReplay
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (entry init)
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic callerReturn_tracePublic observeScalarCode)

theorem ordinaryScalarObs (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

theorem ordinaryTwoMoves_observed {s t : Cpu} (a b c d : GPR)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation [⟨.mov .q (.reg a) (.reg b), 3⟩, ⟨.mov .q (.reg c) (.reg d), 3⟩] s =
      blockObservation [⟨.mov .q (.reg a) (.reg b), 3⟩, ⟨.mov .q (.reg c) (.reg d), 3⟩] t := by
  let i : Instr := ⟨.mov .q (.reg a) (.reg b), 3⟩
  have after (u : Cpu) (live : u.ms = none) : (step i u).rip = u.rip + 3#64 := by
    simp [i, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  change [(s.rip, i, []), ((step i s).rip, _, [])] = [(t.rip, i, []), ((step i t).rip, _, [])]
  rw [after s ls, after t lt, pc]

private theorem observation_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, List.foldl_cons, run]

theorem ordinaryWrapperSetup_observed {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation wrapperSetup s = blockObservation wrapperSetup t := by
  let save := Crypto.Poly1305.X86_64.callerEnter 216#64 7
  let finish : List Instr := [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]
  change blockObservation (save ++ finish) s = blockObservation (save ++ finish) t
  have saved : blockObservation save s = blockObservation save t := by
    rw [ordinaryScalarObs, ordinaryScalarObs]
    exact callerEnter_tracePublic 216 7 pc sp ls lt
  have ready (u : Cpu) (live : u.ms = none) :
      (run save u).rip = u.rip + 17#64 ∧ (run save u).ms = none := by
    rw [show run save u = _ from Crypto.Poly1305.X86_64.caller_enter_execution u 216#64 7 live]
    have state := Crypto.Poly1305.X86_64.entered_caller_state u 216#64 7
    exact ⟨state.2.1, state.1.trans live⟩
  have rs := ready s ls
  have rt := ready t lt
  have line := rs.1.trans ((congrArg (· + 17#64) pc).trans rt.1.symm)
  have after (u : Cpu) (live : u.ms = none) :
      blockObservation finish u = [(u.rip, finish[0]!, []), (u.rip + 3#64, finish[1]!, []),
        (u.rip + 6#64, finish[2]!, [])] := by
    simp [finish, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, BitVec.add_assoc]
  rw [observation_append, observation_append, saved, after _ rs.2, after _ rt.2, line]

theorem ordinaryWrapperRestore_observed {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation wrapperRestore s = blockObservation wrapperRestore t := by
  let zero : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  have view (u : Cpu) (live : u.ms = none) : (step zero u).rip = u.rip + 5#64 ∧
      (step zero u).regs.get .rsp = u.regs.get .rsp ∧ (step zero u).ms = none := by
    simp [zero, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have vs := view s ls
  have vt := view t lt
  change (_, zero, []) :: blockObservation _ (step zero s) = (_, zero, []) :: blockObservation _ (step zero t)
  rw [ordinaryScalarObs, ordinaryScalarObs, pc]
  congr 1
  exact callerReturn_tracePublic 216 7 (vs.1.trans ((congrArg (· + 5#64) pc).trans vt.1.symm))
    (vs.2.1.trans (sp.trans vt.2.1.symm)) vs.2.2 vt.2.2

theorem matchedCall {base : Val} {a b : Authority} {s t : Cpu} {decoder image address}
    {routine : Routine} {off : Nat} {disp : Val}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (left : SeedCallPlacement image address a s off disp) (right : SeedCallPlacement image address b t off disp)
    (fit : off < 2^64)
    (decoded : Crypto.X86_64.FieldReplay.decodeAt decoder image off = some (seedCall disp))
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, LinkedReplay base a s events (step (seedCall disp) s) ∧
      LinkedReplay base b t events (step (seedCall disp) t) ∧ events.length = 1 := by
  have one := machineSeedCall_replays decoder image address a s off disp fit decoded left
  have two := machineSeedCall_replays decoder image address b t off disp fit decoded right
  have eq : (s.rip, seedCall disp, seedCallAccess s) = (t.rip, seedCall disp, seedCallAccess t) := by
    simp only [seedCallAccess, left.site, right.site, stack]
  exact ⟨_, linkedCall fetch one, eq.symm ▸ linkedCall fetch two, rfl⟩

theorem matchedFragment {base : Val} {a b : Authority} {s t : Cpu} {decoder image address}
    {routine : Routine} {code : List Instr}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (left : MachineSeedAccess decoder image address a s code) (right : MachineSeedAccess decoder image address b t code)
    (same : blockObservation code s = blockObservation code t) :
    ∃ events, LinkedReplay base a s events (run code s) ∧
      LinkedReplay base b t events (run code t) ∧ events.length = code.length := by
  obtain ⟨_, p, q⟩ := seedReplay_matched left right same
  exact ⟨_, LinkedReplay.fromScalar fetch p, LinkedReplay.fromScalar fetch q, p.event_count⟩

theorem wrapperFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode entry base v = routineFetch base .wrapper v := by
  intro
  simp [routineFetch, Routine.address, Routine.offset, Routine.image]

private theorem ordinaryLogicalWX {base s m extent auth} (call : CallerEntry base s m extent auth) :
    ∀ p, (logicalAuthority base s m extent).executable p → ¬(logicalAuthority base s m extent).writable p := by
  intro p code written
  rcases written with out | frame
  · exact call.memory.digestImage p ⟨out, code⟩
  · exact call.memory.frameImage p ⟨frame, code⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryInitMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events (initialized s) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events (initialized t) ∧
      events.length ≤ 128 := by
  let authS := logicalAuthority base s m extentS
  let authT := logicalAuthority base t n extentT
  have placeS := callerInitPlacement left
  have placeT := callerInitPlacement right
  have memS := callerInitMemory left
  have memT := callerInitMemory right
  have siteS := initSite_view memS
  have siteT := initSite_view memT
  have infoS := seedWrapperInit_entryView memS
  have infoT := seedWrapperInit_entryView memT
  obtain ⟨_, saveS, saveT, nSave⟩ := matchedFragment (wrapperFetch base) placeS.setup placeT.setup
    (ordinaryWrapperSetup_observed left.running right.running (left.entry.trans right.entry.symm) sp)
  have bothSP := siteS.sp.trans ((congrArg (fun p : Val => p - 264#64) sp).trans siteT.sp.symm)
  obtain ⟨_, callS, callT, nCall⟩ := matchedCall (wrapperFetch base) placeS.call placeT.call
    (by decide) wrapperDispatches.1 bothSP
  have textS := directKeepsText (decoder := seedDecode) placeS.call memS.initCode
    (Crypto.Ed25519.PublicKey.X86_64.fragment_keepsOtherText placeS.setup memS.initCode memS.initBytes)
  have textT := directKeepsText (decoder := seedDecode) placeT.call memT.initCode
    (Crypto.Ed25519.PublicKey.X86_64.fragment_keepsOtherText placeT.setup memT.initCode memT.initBytes)
  obtain ⟨es, initS⟩ := Crypto.SHA512.X86_64.path placeS.initPC placeS.initLive
    (wrapperFragments.1 ▸ textS) placeS.initGrants (ordinaryLogicalWX left)
  obtain ⟨_, initT⟩ := Crypto.SHA512.X86_64.path placeT.initPC placeT.initLive
    (wrapperFragments.1 ▸ textT) placeT.initGrants (ordinaryLogicalWX right)
  have same := Crypto.SHA512.X86_64.trace initS initT (infoS.pc.trans infoT.pc.symm)
    (infoS.state.trans ((congrArg (fun p : Val => p - 264#64) sp).trans infoT.state.symm))
    (infoS.stack.trans ((congrArg (fun p : Val => p - 272#64) sp).trans infoT.stack.symm))
  have iniFetch : ∀ u, Crypto.Poly1305.X86_64.fetch Crypto.SHA512.X86Code (base + 80#64) u =
      routineFetch base .init u := by
    intro u
    rw [← wrapperFragments.1]
    rfl
  refine ⟨_, (saveS.append callS).append (LinkedReplay.fromMultiply iniFetch initS),
    (saveT.append callT).append (same.symm ▸ LinkedReplay.fromMultiply iniFetch initT), ?_⟩
  simp only [List.length_append, nSave, nCall, initS.event_count]
  decide +kernel

end Crypto.SHA512Blocks.X86_64.Caller
