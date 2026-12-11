import Proofs.SHA512OneShot.X86BlockLoopTrace
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic)
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Block (Block)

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

def spillCount : List Instr := blockSetupCode.take 1
def blockStart (n : Nat) (s : Cpu) := if n = 0 then blockPassed s else run spillCount (blockPassed s)
def compressorEnd (n : Nat) (s : Cpu) := runBlocks n (blockStart n s)
def runCompressor (n : Nat) (s : Cpu) := run blockRestoreCode (compressorEnd n s)

theorem spill_effect (s : Cpu) (live : s.ms = none) :
    run spillCount s = {s with mem := s.mem.writeSize .q (frameCount s) (s.regs.get .rdx), rip := s.rip + 8#64} := by
  change step ⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩ s = _
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live (by decide) (by decide)]
  simp [blockCountSlot, frameCount, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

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
  guard : FragmentPlacement base authority (blockSaved s) blockGateCode
  spill : n ≠ 0 → FragmentPlacement base authority (blockPassed s) spillCount
  body : LoopPlacement base authority n (blockStart n s)
  ret : FragmentPlacement base authority (compressorEnd n s) blockRestoreCode

set_option maxRecDepth 8192 in
theorem runCompressor_tracePublic {base a b s t} (left right : List Block)
    (lengths : left.length = right.length)
    (ps : CompressorPlacement base a left.length s) (pt : CompressorPlacement base b right.length t)
    (ls : LoopInputs left (blockStart left.length s)) (rt : LoopInputs right (blockStart right.length t))
    (same : CompressionPublicMatch s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (countS : s.regs.get .rdx = BitVec.ofNat 64 left.length)
    (countT : t.regs.get .rdx = BitVec.ofNat 64 right.length)
    (skipS : s.regs.get .rdx = 0#64 → canonical (s.rip + 1112#64) = true)
    (skipT : t.regs.get .rdx = 0#64 → canonical (t.rip + 1112#64) = true) :
    ∃ code events, BlockReplay base a s code events (runCompressor left.length s) ∧
      BlockReplay base b t code events (runCompressor right.length t) ∧ events.length ≤ 10008 * left.length + 32 := by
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
  obtain ⟨_, gateS, gateT⟩ := blockReplay_matched ps.guard pt.guard (blockGuard_observed savedPC av.1 bv.1)
  have ga := blockGate_effect (blockSaved s) av.1 (by
    intro empty
    rw [av.2.1, BitVec.add_assoc]
    exact skipS (av.2.2.2.2.2.symm.trans empty))
  have gb := blockGate_effect (blockSaved t) bv.1 (by
    intro empty
    rw [bv.2.1, BitVec.add_assoc]
    exact skipT (bv.2.2.2.2.2.symm.trans empty))
  have entryCounts : (blockSaved s).regs.get .rdx = (blockSaved t).regs.get .rdx := by
    rw [av.2.2.2.2.2, bv.2.2.2.2.2, countS, countT, lengths]
  have sameGate : CompressionPublicMatch (blockPassed s) (blockPassed t) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [show (blockPassed s).rip = _ from ga.cursor, show (blockPassed t).rip = _ from gb.cursor, savedPC, entryCounts]
    · rw [show (blockPassed s).regs = _ from ga.registers, show (blockPassed t).regs = _ from gb.registers, av.2.2.1, bv.2.2.1]
      exact congrArg (fun p : Val => p - 48#64 - 648#64) same.unpack.stack
    · rw [show (blockPassed s).regs = _ from ga.registers, show (blockPassed t).regs = _ from gb.registers,
        av.2.2.2.1, bv.2.2.2.1, same.unpack.source]
    · rw [show (blockPassed s).regs = _ from ga.registers, show (blockPassed t).regs = _ from gb.registers,
        av.2.2.2.2.1, bv.2.2.2.2.1]
      exact same.hash
  have body :
      ∃ code es, BlockReplay base a (blockPassed s) code es (compressorEnd left.length s) ∧
        BlockReplay base b (blockPassed t) code es (compressorEnd right.length t) ∧
        CompressionPublicMatch (compressorEnd left.length s) (compressorEnd right.length t) ∧
        (compressorEnd left.length s).ms = none ∧ (compressorEnd right.length t).ms = none ∧
        es.length ≤ 10008 * left.length + 1 := by
    by_cases empty : left.length = 0
    · have emptyT := lengths.symm.trans empty
      rw [compressorEnd, compressorEnd, empty, emptyT]
      simp only [blockStart, if_true, runBlocks]
      exact ⟨[], [], .nil _, .nil _, sameGate, ga.live, gb.live, by simp⟩
    · have nonemptyT : right.length ≠ 0 := lengths ▸ empty
      obtain ⟨spillEvents, spillS, spillT⟩ := blockReplay_matched (ps.spill empty) (pt.spill nonemptyT) (by
        rw [spill_observed, spill_observed, sameGate.unpack.pc, frameCount, frameCount, sameGate.unpack.stack])
      have eqS : blockStart left.length s = run spillCount (blockPassed s) := if_neg empty
      have eqT : blockStart right.length t = run spillCount (blockPassed t) := if_neg nonemptyT
      have nextS := (show blockStart left.length s = _ from eqS.trans (spill_effect _ ga.live))
      have nextT := (show blockStart right.length t = _ from eqT.trans (spill_effect _ gb.live))
      have shared : CompressionPublicMatch (blockStart left.length s) (blockStart right.length t) := by
        rw [nextS, nextT]
        exact ⟨⟨congrArg (· + 8#64) sameGate.unpack.pc, sameGate.unpack.stack, sameGate.unpack.source⟩, sameGate.hash⟩
      have rS : (blockStart left.length s).ms = none := (congrArg Cpu.ms nextS).trans ga.live
      have rT : (blockStart right.length t).ms = none := (congrArg Cpu.ms nextT).trans gb.live
      have present (n : Nat) (u : Cpu) (nz : n ≠ 0) (running : (blockPassed u).ms = none)
          (passed : (blockPassed u).regs.get .rdx = BitVec.ofNat 64 n) :
          (blockStart n u).mem.readSize .q (frameCount (blockStart n u)) = BitVec.ofNat 64 n := by
        rw [blockStart, if_neg nz, spill_effect _ running]
        exact (read64_write64 _ _ _).trans passed
      have nS := present _ s empty ga.live (by rw [show (blockPassed s).regs = _ from ga.registers, av.2.2.2.2.2, countS])
      have nT := present _ t nonemptyT gb.live (by rw [show (blockPassed t).regs = _ from gb.registers, bv.2.2.2.2.2, countT])
      obtain ⟨_, _, bodyS, bodyT, finished, cost⟩ := runBlocks_tracePublic left right lengths ps.body pt.body ls rt shared rS rT nS nT
      -- A separately checked native induction supplies liveness even for the final replay state.
      have alive (xs : List Block) (u : Cpu) (good : LoopInputs xs u) (entryLive : u.ms = none)
          (n : u.mem.readSize .q (frameCount u) = BitVec.ofNat 64 xs.length) :
          (runBlocks xs.length u).ms = none := by
        induction xs generalizing u with
        | nil => exact entryLive
        | cons block rest ih =>
          obtain ⟨first, tail⟩ := good
          have counter : u.mem.readSize .q (frameCount u) = BitVec.ofNat 64 rest.length + 1#64 := by
            simpa only [List.length_cons, BitVec.ofNat_add] using n
          have after := runBlock_hash u block first _ entryLive counter
          exact ih _ tail after.live after.count
      have beginS : BlockReplay base a (blockPassed s) spillCount spillEvents (blockStart left.length s) := by
        simpa only [eqS] using spillS
      have beginT : BlockReplay base b (blockPassed t) spillCount spillEvents (blockStart right.length t) := by
        simpa only [eqT] using spillT
      refine ⟨_, _, beginS.append bodyS, beginT.append bodyT, finished, alive _ _ ls rS nS, alive _ _ rt rT nT, ?_⟩
      rw [List.length_append, spillS.event_count]
      have width : spillCount.length = 1 := by decide +kernel
      omega
  obtain ⟨_, _, mainS, mainT, ready, outS, outT, cost⟩ := body
  have leaveMatch : blockObservation blockRestoreCode (compressorEnd left.length s) =
      blockObservation blockRestoreCode (compressorEnd right.length t) := by
    rw [observation_eq, observation_eq]
    exact callerReturn_tracePublic 648 7 ready.unpack.pc ready.unpack.stack outS outT
  obtain ⟨_, endS, endT⟩ := blockReplay_matched ps.ret pt.ret leaveMatch
  refine ⟨_, _, (((savedS.append gateS).append mainS).append endS),
    (((savedT.append gateT).append mainT).append endT), ?_⟩
  rw [List.length_append, List.length_append, List.length_append, savedS.event_count, gateS.event_count, endS.event_count]
  have bounded : blockEnterCode.length + blockGateCode.length + blockRestoreCode.length + 1 ≤ 32 := by decide +kernel
  omega

end Crypto.SHA512OneShot.X86_64
