import Proofs.SHA512OneShot.X86BlockLoopTrace
import Proofs.SHA512Blocks.X86CompressionResult
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.SHA512Blocks.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic)
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512OneShot.X86_64 (LoopPlacement LoopInputs blockGate_effect runBlocks runBlocks_tracePublic runBlocks_frame runBlock_hash)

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
private theorem spill_observed (s : Cpu) :
    blockObservation spillCount s =
      [(s.rip, ⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩, [⟨true, frameCount s, 8⟩])] := by
  simp [spillCount, blockSetupCode, blockCountSlot, frameCount, blockObservation, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

set_option maxRecDepth 8192 in
structure CompressorPlacement (base : Val) (authority : Authority) (n : Nat) (s : Cpu) where
  save : FragmentPlacement base authority s blockEnterCode
  count : FragmentPlacement base authority (blockSaved s) [countLoad]
  guard : FragmentPlacement base authority (counted s) blockGateCode
  spill : n ≠ 0 → FragmentPlacement base authority (gated s) spillCount
  body : LoopPlacement base authority n (start n s)
  status : FragmentPlacement base authority (computed n s) [statusWrite]
  ret : FragmentPlacement base authority (positioned n s) blockRestoreCode

set_option maxRecDepth 8192 in
private theorem entry_tracePublic {base a b s t}
    {p q : Nat} (ps : CompressorPlacement base a p s) (pt : CompressorPlacement base b q t)
    (same : CompressionPublicMatch s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (address : s.regs.get .rdx = t.regs.get .rdx)
    (entryCounts : (counted s).regs.get .rdx = (counted t).regs.get .rdx)
    (skipS : (counted s).regs.get .rdx = 0#64 → canonical (s.rip + 1115#64) = true)
    (skipT : (counted t).regs.get .rdx = 0#64 → canonical (t.rip + 1115#64) = true) :
    ∃ code events, BlockReplay base a s code events (gated s) ∧
      BlockReplay base b t code events (gated t) ∧ CompressionPublicMatch (gated s) (gated t) ∧
      (gated s).ms = none ∧ (gated t).ms = none ∧
      (gated s).regs.get .rdx = (counted s).regs.get .rdx ∧
      (gated t).regs.get .rdx = (counted t).regs.get .rdx ∧ events.length ≤ 12 := by
  have saveMatch : blockObservation blockEnterCode s = blockObservation blockEnterCode t := by
    rw [observation_eq, observation_eq]
    exact callerEnter_tracePublic 648 7 same.unpack.pc same.unpack.stack liveS liveT
  obtain ⟨_, savedS, savedT⟩ := blockReplay_matched ps.save pt.save saveMatch
  have facts (u : Cpu) (live : u.ms = none) :
      (blockSaved u).ms = none ∧ (blockSaved u).rip = u.rip + 17#64 ∧
      (blockSaved u).regs.get .rsp = callerStack u 648#64 ∧
      (blockSaved u).regs.get .rsi = u.regs.get .rsi ∧ (blockSaved u).regs.get .rdi = u.regs.get .rdi ∧
      (blockSaved u).regs.get .rdx = u.regs.get .rdx := by
    rw [show blockSaved u = _ from caller_enter_execution u 648#64 7 live]
    have state := entered_caller_state u 648#64 7
    refine ⟨state.1.trans live, state.2.1, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [state.2.2.1]
      simp [Regs.get_set_ne]
  have av := facts s liveS
  have bv := facts t liveT
  have savedPC := av.2.1.trans ((congrArg (· + 17#64) same.unpack.pc).trans bv.2.1.symm)
  have pointer := av.2.2.2.2.2.trans (address.trans bv.2.2.2.2.2.symm)
  have observeCount : blockObservation [countLoad] (blockSaved s) =
      blockObservation [countLoad] (blockSaved t) := by
    exact countLoad_public savedPC pointer
  obtain ⟨_, loadedS, loadedT⟩ := blockReplay_matched ps.count pt.count observeCount
  have countFacts (u : Cpu) (live : (blockSaved u).ms = none) :
      (counted u).ms = none ∧ (counted u).rip = (blockSaved u).rip + 3#64 ∧
      (counted u).regs.get .rsp = (blockSaved u).regs.get .rsp ∧
      (counted u).regs.get .rsi = (blockSaved u).regs.get .rsi ∧
      (counted u).regs.get .rdi = (blockSaved u).regs.get .rdi := by
    unfold counted
    rw [countLoad_effect _ live]
    exact ⟨live, rfl, by simp [Regs.get_set_ne], by simp [Regs.get_set_ne], by simp [Regs.get_set_ne]⟩
  have ca := countFacts s av.1
  have cb := countFacts t bv.1
  have guardPC := ca.2.1.trans ((congrArg (· + 3#64) savedPC).trans cb.2.1.symm)
  obtain ⟨_, gateS, gateT⟩ := blockReplay_matched ps.guard pt.guard (blockGuard_observed guardPC ca.1 cb.1)
  have ga := blockGate_effect (counted s) ca.1 (by
    intro empty
    rw [ca.2.1, av.2.1, BitVec.add_assoc, BitVec.add_assoc]
    exact skipS empty)
  have gb := blockGate_effect (counted t) cb.1 (by
    intro empty
    rw [cb.2.1, bv.2.1, BitVec.add_assoc, BitVec.add_assoc]
    exact skipT empty)
  have sameGate : CompressionPublicMatch (gated s) (gated t) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [show (gated s).rip = _ from ga.cursor, show (gated t).rip = _ from gb.cursor, guardPC, entryCounts]
    · rw [show (gated s).regs = _ from ga.registers, show (gated t).regs = _ from gb.registers, ca.2.2.1, cb.2.2.1, av.2.2.1, bv.2.2.1]
      exact congrArg (fun p : Val => p - 48#64 - 648#64) same.unpack.stack
    · rw [show (gated s).regs = _ from ga.registers, show (gated t).regs = _ from gb.registers,
        ca.2.2.2.1, cb.2.2.2.1, av.2.2.2.1, bv.2.2.2.1, same.unpack.source]
    · rw [show (gated s).regs = _ from ga.registers, show (gated t).regs = _ from gb.registers,
        ca.2.2.2.2, cb.2.2.2.2, av.2.2.2.2.1, bv.2.2.2.2.1]
      exact same.hash
  refine ⟨_, _, (savedS.append loadedS).append gateS, (savedT.append loadedT).append gateT,
    sameGate, ga.live, gb.live, congrArg (fun r => r.get .rdx) ga.registers,
    congrArg (fun r => r.get .rdx) gb.registers, ?_⟩
  rw [List.length_append, List.length_append, savedS.event_count, loadedS.event_count, gateS.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem loop_tracePublic {base a b s t} (left right : List Block)
    (lengths : left.length = right.length)
    (ps : CompressorPlacement base a left.length s) (pt : CompressorPlacement base b right.length t)
    (ls : LoopInputs left (start left.length s)) (rt : LoopInputs right (start right.length t))
    (sameGate : CompressionPublicMatch (gated s) (gated t))
    (liveS : (gated s).ms = none) (liveT : (gated t).ms = none)
    (countS : (gated s).regs.get .rdx = BitVec.ofNat 64 left.length)
    (countT : (gated t).regs.get .rdx = BitVec.ofNat 64 right.length) :
    ∃ code es, BlockReplay base a (gated s) code es (computed left.length s) ∧
      BlockReplay base b (gated t) code es (computed right.length t) ∧
      CompressionPublicMatch (computed left.length s) (computed right.length t) ∧
      (computed left.length s).ms = none ∧ (computed right.length t).ms = none ∧
      es.length ≤ 10008 * left.length + 1 := by
  by_cases empty : left.length = 0
  · have emptyT := lengths.symm.trans empty
    rw [computed, computed, empty, emptyT]
    simp only [start, if_true, runBlocks]
    exact ⟨[], [], .nil _, .nil _, sameGate, liveS, liveT, by simp⟩
  · have nonemptyT : right.length ≠ 0 := lengths ▸ empty
    obtain ⟨spillEvents, spillS, spillT⟩ := blockReplay_matched (ps.spill empty) (pt.spill nonemptyT) (by
      rw [spill_observed, spill_observed, sameGate.unpack.pc, frameCount, frameCount, sameGate.unpack.stack])
    have eqS : start left.length s = run spillCount (gated s) := if_neg empty
    have eqT : start right.length t = run spillCount (gated t) := if_neg nonemptyT
    have nextS := (show start left.length s = _ from eqS.trans (spill_effect _ liveS))
    have nextT := (show start right.length t = _ from eqT.trans (spill_effect _ liveT))
    have shared : CompressionPublicMatch (start left.length s) (start right.length t) := by
      rw [nextS, nextT]
      exact ⟨⟨congrArg (· + 8#64) sameGate.unpack.pc, sameGate.unpack.stack, sameGate.unpack.source⟩, sameGate.hash⟩
    have rS : (start left.length s).ms = none := (congrArg Cpu.ms nextS).trans liveS
    have rT : (start right.length t).ms = none := (congrArg Cpu.ms nextT).trans liveT
    have present (n : Nat) (u : Cpu) (nz : n ≠ 0) (running : (gated u).ms = none)
        (passed : (gated u).regs.get .rdx = BitVec.ofNat 64 n) :
        (start n u).mem.readSize .q (frameCount (start n u)) = BitVec.ofNat 64 n := by
      rw [start, if_neg nz, spill_effect _ running]
      exact (read64_write64 _ _ _).trans passed
    have nS := present _ s empty liveS countS
    have nT := present _ t nonemptyT liveT countT
    obtain ⟨_, _, bodyS, bodyT, finished, cost⟩ := runBlocks_tracePublic left right lengths ps.body pt.body ls rt shared rS rT nS nT
    have beginS : BlockReplay base a (gated s) spillCount spillEvents (start left.length s) := by
      simpa only [eqS] using spillS
    have beginT : BlockReplay base b (gated t) spillCount spillEvents (start right.length t) := by
      simpa only [eqT] using spillT
    refine ⟨_, _, beginS.append bodyS, beginT.append bodyT, finished, (runBlocks_frame left _ ls rS nS).live, (runBlocks_frame right _ rt rT nT).live, ?_⟩
    rw [List.length_append, spillS.event_count]
    have width : spillCount.length = 1 := by decide +kernel
    omega

private theorem epilogue_tracePublic {base a b u v}
    (statusU : FragmentPlacement base a u [statusWrite])
    (statusV : FragmentPlacement base b v [statusWrite])
    (returnU : FragmentPlacement base a (step statusWrite u) blockRestoreCode)
    (returnV : FragmentPlacement base b (step statusWrite v) blockRestoreCode)
    (ready : CompressionPublicMatch u v) (outS : u.ms = none) (outT : v.ms = none) :
    ∃ code events,
      BlockReplay base a u code events (run blockRestoreCode (step statusWrite u)) ∧
      BlockReplay base b v code events (run blockRestoreCode (step statusWrite v)) ∧ events.length ≤ 12 := by
  have observeStatus : blockObservation [statusWrite] u =
      blockObservation [statusWrite] v := by
    change [( u.rip, statusWrite, [])] =
      [(v.rip, statusWrite, [])]
    rw [ready.unpack.pc]
  obtain ⟨_, statusS, statusT⟩ := blockReplay_matched statusU statusV observeStatus
  have endSends := statusWrite_effect u outS
  have endTends := statusWrite_effect v outT
  have resetPC (u : Cpu) (alive : u.ms = none) : (step statusWrite u).rip = u.rip + 2#64 := by
    simp [statusWrite, step, Cpu.stopped, alive, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags]
  have pc : (step statusWrite u).rip = (step statusWrite v).rip :=
    (resetPC _ outS).trans ((congrArg (· + 2#64) ready.unpack.pc).trans (resetPC _ outT).symm)
  have sp : (step statusWrite u).regs.get .rsp = (step statusWrite v).regs.get .rsp :=
    endSends.2.2.1.trans (ready.unpack.stack.trans endTends.2.2.1.symm)
  have leaveMatch : blockObservation blockRestoreCode (step statusWrite u) =
      blockObservation blockRestoreCode (step statusWrite v) := by
    rw [observation_eq, observation_eq]
    exact callerReturn_tracePublic 648 7 pc sp endSends.2.2.2 endTends.2.2.2
  obtain ⟨_, endS, endT⟩ := blockReplay_matched returnU returnV leaveMatch
  refine ⟨_, _, statusS.append endS, statusT.append endT, ?_⟩
  rw [List.length_append, statusS.event_count, endS.event_count]
  decide +kernel

set_option maxRecDepth 8192 in
theorem runCompressor_tracePublic {base a b s t} (left right : List Block)
    (lengths : left.length = right.length)
    (ps : CompressorPlacement base a left.length s) (pt : CompressorPlacement base b right.length t)
    (ls : LoopInputs left (start left.length s)) (rt : LoopInputs right (start right.length t))
    (same : CompressionPublicMatch s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (address : s.regs.get .rdx = t.regs.get .rdx)
    (countS : (counted s).regs.get .rdx = BitVec.ofNat 64 left.length)
    (countT : (counted t).regs.get .rdx = BitVec.ofNat 64 right.length)
    (skipS : (counted s).regs.get .rdx = 0#64 → canonical (s.rip + 1115#64) = true)
    (skipT : (counted t).regs.get .rdx = 0#64 → canonical (t.rip + 1115#64) = true) :
    ∃ code events, BlockReplay base a s code events (returned left.length s) ∧
      BlockReplay base b t code events (returned right.length t) ∧ events.length ≤ 10008 * left.length + 32 := by
  have sameCount : (counted s).regs.get .rdx = (counted t).regs.get .rdx := by rw [countS, countT, lengths]
  obtain ⟨_, front, entryS, entryT, gate, gatedS, gatedT, wordS, wordT, frontCost⟩ :=
    entry_tracePublic ps pt same liveS liveT address sameCount skipS skipT
  obtain ⟨_, middle, loopS, loopT, ready, outS, outT, loopCost⟩ :=
    loop_tracePublic left right lengths ps pt ls rt gate gatedS gatedT (wordS.trans countS) (wordT.trans countT)
  obtain ⟨_, last, retS, retT, lastCost⟩ := epilogue_tracePublic ps.status pt.status ps.ret pt.ret ready outS outT
  refine ⟨_, _, (entryS.append loopS).append retS, (entryT.append loopT).append retT, ?_⟩
  rw [List.length_append, List.length_append]
  omega

end Crypto.SHA512Blocks.X86_64
