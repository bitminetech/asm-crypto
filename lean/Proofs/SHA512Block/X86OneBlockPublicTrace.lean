import Proofs.SHA512Block.X86OneBlockReplay
import Proofs.SHA512Block.X86CompressionPublicTrace
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic)

private theorem observation_eq (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (s.rip, i, (localAccesses s i).getD [])) (ih (step i s))

private theorem blockGuard_observed {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation blockGateCode s = blockObservation blockGateCode t := by
  let test : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  have testPC (u : Cpu) (live : u.ms = none) : (step test u).rip = u.rip + 3#64 := by
    simp [test, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]
  change [(s.rip, test, []), ((step test s).rip, _, [])] = [(t.rip, test, []), ((step test t).rip, _, [])]
  rw [testPC s ls, testPC t lt, pc]

set_option maxRecDepth 8192 in
private theorem blockSetup_observed {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation blockSetupCode s = blockObservation blockSetupCode t := by
  let store : Instr := ⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩
  have storePC (u : Cpu) (live : u.ms = none) : (step store u).rip = u.rip + 8#64 := by
    simp [store, blockCountSlot, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.writeMem, Cpu.setRip]
  have access (u : Cpu) : (localAccesses u store).getD [] = [⟨true, u.regs.get .rsp + 640#64, 8⟩] := by
    simp [store, blockCountSlot, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  change ([(s.rip, store, (localAccesses s store).getD []), ((step store s).rip, _, [])] : List Event) =
    [(t.rip, store, (localAccesses t store).getD []), ((step store t).rip, _, [])]
  rw [access, access, storePC s ls, storePC t lt, pc, sp]

set_option maxRecDepth 8192 in
private theorem blockStop_observed {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation blockLoopEndCode s = blockObservation blockLoopEndCode t := by
  let next : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm (-128#64)), 4⟩
  let dec : Instr := ⟨.un .dec .q (.mem blockCountSlot), 8⟩
  have advance (u : Cpu) (live : u.ms = none) :
      (step next u).rip = u.rip + 4#64 ∧ (step next u).regs.get .rsp = u.regs.get .rsp ∧ (step next u).ms = none := by
    rw [show step next u = advanceSource u from advanceSource_effect u live]
    simp [advanceSource, live, Regs.get_set_ne]
  have after (u : Cpu) (live : u.ms = none) : (step dec u).rip = u.rip + 8#64 := by
    simp [dec, blockCountSlot, Operand.isMem, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Cpu.setFlags, Cpu.setRip]
  have as_ := advance s ls
  have at_ := advance t lt
  have access (u : Cpu) : (localAccesses u dec).getD [] =
      [⟨false, u.regs.get .rsp + 640#64, 8⟩, ⟨true, u.regs.get .rsp + 640#64, 8⟩] := by
    simp [dec, blockCountSlot, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  change ([(s.rip, next, []), ((step next s).rip, dec, (localAccesses (step next s) dec).getD []),
      ((step dec (step next s)).rip, _, [])] : List Event) =
    [(t.rip, next, []), ((step next t).rip, dec, (localAccesses (step next t) dec).getD []),
      ((step dec (step next t)).rip, _, [])]
  rw [access, access, after _ as_.2.2, after _ at_.2.2, as_.1, at_.1, as_.2.1, at_.2.1, pc, sp]

set_option maxRecDepth 8192 in
theorem oneBlock_linkedReplayPublic_count {base a b s t}
    (ps : OneBlockPlacement base a s) (pt : OneBlockPlacement base b t)
    (is : OneBlockData s) (it : OneBlockData t) (same : CompressionPublicMatch s t) :
    ∃ code es, BlockReplay base a s code es (blockReturned s) ∧ BlockReplay base b t code es (blockReturned t) ∧ es.length ≤ 10128 := by
  have saveObserved : blockObservation blockEnterCode s = blockObservation blockEnterCode t := by
    rw [observation_eq, observation_eq]
    exact callerEnter_tracePublic 648 7 same.unpack.pc same.unpack.stack is.live it.live
  obtain ⟨_, savedS, savedT⟩ := blockReplay_matched ps.save pt.save saveObserved
  have saveState (u : Cpu) (live : u.ms = none) : (blockSaved u).rip = u.rip + 17#64 ∧ (blockSaved u).ms = none := by
    rw [show blockSaved u = _ from caller_enter_execution u 648#64 7 live]
    have state := entered_caller_state u 648#64 7
    exact ⟨state.2.1, state.1.trans live⟩
  have as_ := saveState s is.live
  have at_ := saveState t it.live
  have savedPC := as_.1.trans ((congrArg (· + 17#64) same.unpack.pc).trans at_.1.symm)
  obtain ⟨_, gateS, gateT⟩ := blockReplay_matched ps.guard pt.guard (blockGuard_observed savedPC as_.2 at_.2)
  have bs := blockPrepared_effect s is.count is.live
  have bt := blockPrepared_effect t it.count it.live
  have throughGuardPC : (blockPassed s).rip = (blockPassed t).rip := by
    have atS := (blockGate_effect (blockSaved s) (by
      rw [show blockSaved s = _ from caller_enter_execution s 648#64 7 is.live,
        (entered_caller_state s 648#64 7).2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
      exact is.count) as_.2).pc
    have atT := (blockGate_effect (blockSaved t) (by
      rw [show blockSaved t = _ from caller_enter_execution t 648#64 7 it.live,
        (entered_caller_state t 648#64 7).2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
      exact it.count) at_.2).pc
    exact atS.trans ((congrArg (· + 9#64) savedPC).trans atT.symm)
  have passLiveS : (blockPassed s).ms = none := by cases ps.setup with | next first _ => exact first.live
  have passLiveT : (blockPassed t).ms = none := by cases pt.setup with | next first _ => exact first.live
  have sp : (blockPrepared s).regs.get .rsp = (blockPrepared t).regs.get .rsp :=
    bs.stack.trans ((congrArg (fun p : Val => p - 48#64 - 648#64) same.unpack.stack).trans bt.stack.symm)
  have guardSP : (blockPassed s).regs.get .rsp = (blockPassed t).regs.get .rsp :=
    (blockSetup_effect _ passLiveS).stack.symm.trans (sp.trans (blockSetup_effect _ passLiveT).stack)
  obtain ⟨_, setupS, setupT⟩ := blockReplay_matched ps.setup pt.setup
    (blockSetup_observed throughGuardPC guardSP passLiveS passLiveT)
  have entryPC := bs.pc.trans ((congrArg (· + 36#64) same.unpack.pc).trans bt.pc.symm)
  have entrySrc := bs.source.trans (same.unpack.source.trans bt.source.symm)
  have entryHash := bs.hash.trans (same.hash.trans bt.hash.symm)
  obtain ⟨_, _, compressS, compressT, compressCount⟩ := compressor_linkedReplayPublic_count ps.compressor pt.compressor
    is.compress it.compress ⟨⟨entryPC, sp, entrySrc⟩, entryHash⟩
  have cs := compressorDigest_progress (blockPrepared s) is.compress
  have ct := compressorDigest_progress (blockPrepared t) it.compress
  have compressedPC := cs.pc.trans ((congrArg (· + 1058#64) entryPC).trans ct.pc.symm)
  have compressedSP := cs.stack.trans (sp.trans ct.stack.symm)
  obtain ⟨_, stopS, stopT⟩ := blockReplay_matched ps.stop pt.stop (blockStop_observed compressedPC compressedSP cs.live ct.live)
  have rs := returningView s is
  have rt := returningView t it
  have returnPC := rs.pc.trans ((congrArg (· + 18#64) compressedPC).trans rt.pc.symm)
  have returnSP := rs.stack.trans (compressedSP.trans rt.stack.symm)
  have returnObserved : blockObservation blockRestoreCode (blockReturning s) =
      blockObservation blockRestoreCode (blockReturning t) := by
    rw [observation_eq, observation_eq]
    exact callerReturn_tracePublic 648 7 returnPC returnSP rs.live rt.live
  obtain ⟨_, retS, retT⟩ := blockReplay_matched ps.ret pt.ret returnObserved
  refine ⟨_, _, ((((savedS.append gateS).append setupS).append compressS).append stopS).append retS,
    ((((savedT.append gateT).append setupT).append compressT).append stopT).append retT, ?_⟩
  have localCount : blockEnterCode.length + blockGateCode.length + blockSetupCode.length +
      blockLoopEndCode.length + blockRestoreCode.length ≤ 128 := by decide +kernel
  simp only [List.length_append, savedS.event_count, gateS.event_count, setupS.event_count,
    stopS.event_count, retS.event_count]
  omega

set_option maxRecDepth 8192 in
theorem oneBlock_linkedReplayPublic {base a b s t}
    (ps : OneBlockPlacement base a s) (pt : OneBlockPlacement base b t)
    (is : OneBlockData s) (it : OneBlockData t) (same : CompressionPublicMatch s t) :
    ∃ code es, BlockReplay base a s code es (blockReturned s) ∧ BlockReplay base b t code es (blockReturned t) := by
  obtain ⟨code, es, a', b', _⟩ := oneBlock_linkedReplayPublic_count ps pt is it same
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
