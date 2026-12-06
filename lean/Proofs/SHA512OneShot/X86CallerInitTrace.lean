import Proofs.SHA512OneShot.X86LinkedReplay
import Proofs.Ed25519PublicKey.X86LinkedHashTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey.X86_64 (blockObservation_eq_scalar callerEnter_tracePublic
  wrapperInitSite_view seedWrapperInit_entryView)

private theorem observation_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, List.foldl_cons, run]

private theorem wrapperSetup_observed {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation wrapperSetup s = blockObservation wrapperSetup t := by
  let save := Crypto.Poly1305.X86_64.callerEnter 216#64 7
  let finish : List Instr := [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]
  change blockObservation (save ++ finish) s = blockObservation (save ++ finish) t
  have saved : blockObservation save s = blockObservation save t := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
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

theorem call_matched {base a b s t routine decoder image address off disp}
    (fetch : ∀ v, Crypto.X86_64.FieldReplay.fetch decoder image address v = routineFetch base routine v)
    (ps : SeedCallPlacement image address a s off disp) (pt : SeedCallPlacement image address b t off disp)
    (fits : off < 2 ^ 64) (decodes : Crypto.X86_64.FieldReplay.decodeAt decoder image off = some (seedCall disp))
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, LinkedReplay base a s events (step (seedCall disp) s) ∧
      LinkedReplay base b t events (step (seedCall disp) t) ∧ events.length = 1 := by
  have cs := machineSeedCall_replays decoder image address a s off disp fits decodes ps
  have ct := machineSeedCall_replays decoder image address b t off disp fits decodes pt
  have same : (s.rip, seedCall disp, seedCallAccess s) = (t.rip, seedCall disp, seedCallAccess t) := by
    simp only [seedCallAccess, ps.site, pt.site, sp]
  exact ⟨_, linkedCall fetch cs, same.symm ▸ linkedCall fetch ct, rfl⟩

private theorem callerLogical_wx {base s m extent auth} (call : CallerEntry base s m extent auth) :
    ∀ p, (logicalAuthority base s m extent).executable p → ¬(logicalAuthority base s m extent).writable p := by
  intro p code writable
  rcases writable with dest | frame
  · exact call.memory.digestImage p ⟨dest, code⟩
  · exact call.memory.frameImage p ⟨frame, code⟩

set_option maxRecDepth 8192 in
theorem callerInit_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events (wrapperInitialized s) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events (wrapperInitialized t) ∧
      events.length ≤ 128 := by
  let authS := logicalAuthority base s m extentS
  let authT := logicalAuthority base t n extentT
  have ps := callerInitPlacement left
  have pt := callerInitPlacement right
  have ms := callerInitMemory left
  have mt := callerInitMemory right
  have vs := wrapperInitSite_view ms
  have vt := wrapperInitSite_view mt
  have is_ := seedWrapperInit_entryView ms
  have it := seedWrapperInit_entryView mt
  obtain ⟨_, setupS, setupT⟩ := seedReplay_matched ps.setup pt.setup
    (wrapperSetup_observed left.running right.running (left.entry.trans right.entry.symm) sp)
  have callFetch : ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode wrapperImage base v = routineFetch base .wrapper v := by
    intro v
    simp [routineFetch, Routine.image, Routine.address, Routine.offset]
  have siteSP := vs.sp.trans ((congrArg (fun p : Val => p - 264#64) sp).trans vt.sp.symm)
  obtain ⟨_, callS, callT, callCount⟩ := call_matched callFetch ps.call pt.call (by decide) wrapper_calls.1 siteSP
  have nativeS := (LinkedReplay.fromScalar callFetch setupS).append callS
  have nativeT := (LinkedReplay.fromScalar callFetch setupT).append callT
  have loadedS : Crypto.X86_64.FieldReplay.loaded Crypto.SHA512.X86Code (base + 80#64) (wrapperInitEntry s) := by
    rw [← wrapperPaths_decode.1]
    exact nativeS.keepsText ms.initBytes ms.initCode
  have loadedT : Crypto.X86_64.FieldReplay.loaded Crypto.SHA512.X86Code (base + 80#64) (wrapperInitEntry t) := by
    rw [← wrapperPaths_decode.1]
    exact nativeT.keepsText mt.initBytes mt.initCode
  obtain ⟨ei, initS⟩ := Crypto.SHA512.X86_64.path ps.initPC ps.initLive loadedS ps.initGrants (callerLogical_wx left)
  obtain ⟨_, initT⟩ := Crypto.SHA512.X86_64.path pt.initPC pt.initLive loadedT pt.initGrants (callerLogical_wx right)
  have initFetch : ∀ v, Crypto.Poly1305.X86_64.fetch Crypto.SHA512.X86Code (base + 80#64) v =
      routineFetch base .init v := by
    intro v
    rw [← wrapperPaths_decode.1]
    rfl
  have initSame := Crypto.SHA512.X86_64.trace initS initT (is_.pc.trans it.pc.symm)
    (is_.state.trans ((congrArg (fun p : Val => p - 264#64) sp).trans it.state.symm))
    (is_.stack.trans ((congrArg (fun p : Val => p - 272#64) sp).trans it.stack.symm))
  refine ⟨_, nativeS.append (LinkedReplay.fromMultiply initFetch initS),
    nativeT.append (initSame.symm ▸ LinkedReplay.fromMultiply initFetch initT), ?_⟩
  simp only [List.length_append, setupS.event_count, callCount, initS.event_count]
  decide +kernel

end Crypto.SHA512OneShot.X86_64
