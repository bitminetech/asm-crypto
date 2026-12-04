import Proofs.AES128GHASH.X86.PublicPaths

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

private theorem prepare_check : checkFragment 0x5b prepareBlock = true := by decide +kernel
private theorem commit_check : checkFragment 0xcd commitBlock = true := by decide +kernel
private theorem commit_empty (s : Cpu) : dataTrace commitBlock s = [] := rfl

private theorem empty_check : checkFragment 0x2b emptyGate = true := by decide +kernel
private theorem full_check : checkFragment 0x34 fullGate = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem block_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {left right : List Event} (pcS : s.rip = base + 0x5b#64) (pcT : t.rip = s.rip)
    (canonicalProduct : canonical (base + 0x87#64) = true)
    (cursor : s.regs.get .rdx = t.regs.get .rdx)
    (pathS : Replay base a s block_code left outS) (pathT : Replay base b t block_code right outT) :
    left = right := by
  obtain ⟨pS, restS, outerS, prepS, afterS⟩ := pathS.split (front := prepareBlock) (back := multiplicationCode 128 ++ commitBlock)
  obtain ⟨pT, restT, outerT, prepT, afterT⟩ := pathT.split (front := prepareBlock) (back := multiplicationCode 128 ++ commitBlock)
  obtain ⟨mS, cS, splitS, multS, commitS⟩ := afterS.split (front := multiplicationCode 128) (back := commitBlock)
  obtain ⟨mT, cT, splitT, multT, commitT⟩ := afterT.split (front := multiplicationCode 128) (back := commitBlock)
  have liveS : s.ms = none := prepS.current_live
  have liveT : t.ms = none := prepT.current_live
  have data : dataTrace prepareBlock s = dataTrace prepareBlock t := by
    rw [prepare_trace s liveS, prepare_trace t liveT, cursor]
  have ePrep := fragment_public prepare_check pcT.symm data prepS prepT
  let u := execute prepareBlock s
  let v := execute prepareBlock t
  have stateS : Prepared s u := prepare_effect s liveS
  have stateT : Prepared t v := prepare_effect t liveT
  have product : u.rip = base + 0x87#64 := by rw [stateS.pc, pcS, BitVec.add_assoc]; rfl
  have samePC : u.rip = v.rip := by rw [stateS.pc, stateT.pc, pcT]
  have canS : canonical u.rip = true := product ▸ canonicalProduct
  have canT : canonical v.rip = true := samePC ▸ canS
  have emptyS : (values u.regs).sum = ⟨0, 0⟩ := congrArg LimbsState.sum stateS.values
  have emptyT : (values v.regs).sum = ⟨0, 0⟩ := congrArg LimbsState.sum stateT.values
  have eMultiply := multiply_public samePC canS stateS.active stateT.active stateS.rounds stateT.rounds
    emptyS emptyT 128 (by decide) multS multT
  rw [multiply_code_run] at commitS commitT
  have endS := (multiply_effect u stateS.active canS stateS.rounds emptyS 128 (by decide)).2.2.2.1
  have endT := (multiply_effect v stateT.active canT stateT.rounds emptyT 128 (by decide)).2.2.2.1
  have commitPC : (multiply u 128).rip = (multiply v 128).rip := by rw [endS, endT, samePC]
  have noData : dataTrace commitBlock (multiply u 128) = dataTrace commitBlock (multiply v 128) :=
    (commit_empty _).trans (commit_empty _).symm
  have eCommit := fragment_public commit_check commitPC noData commitS commitT
  rw [outerS, outerT, splitS, splitT, ePrep, eMultiply, eCommit]

theorem execute_append_public (before after : List Instr) (s : Cpu) :
    execute (before ++ after) s = execute after (execute before s) := by
  simp only [execute, List.foldl_append]

theorem guards_code_run (s : Cpu) : execute (emptyGate ++ fullGate) s = guards s := by
  rw [execute_append_public]
  rfl

theorem guards_public {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (pcS : s.rip = base + 0x2b#64) (pcT : t.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (liveS : s.ms = none) (liveT : t.ms = none)
    (nonemptyS : count s ≠ 0#64) (nonemptyT : count t ≠ 0#64)
    (pathS : Replay base a s (emptyGate ++ fullGate) left outS)
    (pathT : Replay base b t (emptyGate ++ fullGate) right outT) : left = right := by
  obtain ⟨aS, bS, joinS, emptyS, fullS⟩ := pathS.split (front := emptyGate) (back := fullGate)
  obtain ⟨aT, bT, joinT, emptyT, fullT⟩ := pathT.split (front := emptyGate) (back := fullGate)
  have eEmpty := fragment_public empty_check (pcS.trans pcT.symm) rfl emptyS emptyT
  obtain ⟨inS, _⟩ := gate_continues pcS targets liveS nonemptyS
  obtain ⟨inT, _⟩ := gate_continues pcT targets liveT nonemptyT
  have eFull := fragment_public full_check (inS.trans inT.symm) rfl fullS fullT
  rw [joinS, joinT, eEmpty, eFull]

theorem full_cycle_public {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (pcS : s.rip = base + 0x2b#64) (pcT : t.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (liveS : s.ms = none) (liveT : t.ms = none)
    (lenS : 16 ≤ (count s).toNat) (lenT : 16 ≤ (count t).toNat)
    (src : s.regs.get .rdx = t.regs.get .rdx)
    (pathS : Replay base a s fullCycleCode left outS)
    (pathT : Replay base b t fullCycleCode right outT) : left = right := by
  have nonzero (u : Cpu) (n : 16 ≤ (count u).toNat) : count u ≠ 0#64 := by
    intro z
    rw [z] at n
    exact (by decide : ¬ 16 ≤ (0#64).toNat) n
  have neS := nonzero s lenS
  have neT := nonzero t lenT
  obtain ⟨gS, bS, joinS, gateS, blockS⟩ := pathS.split (front := emptyGate ++ fullGate) (back := block_code)
  obtain ⟨gT, bT, joinT, gateT, blockT⟩ := pathT.split (front := emptyGate ++ fullGate) (back := block_code)
  have eGates := guards_public pcS pcT targets liveS liveT neS neT gateS gateT
  obtain ⟨nextS, frameS⟩ := guards_effect pcS targets liveS neS
  obtain ⟨nextT, frameT⟩ := guards_effect pcT targets liveT neT
  rw [if_pos lenS] at nextS
  rw [if_pos lenT] at nextT
  rw [guards_code_run] at blockS blockT
  have cursor : (guards s).regs.get .rdx = (guards t).regs.get .rdx := by
    rw [frameS.regs, frameT.regs, src]
  have eBlock := block_public nextS (nextT.trans nextS.symm) targets.product cursor blockS blockT
  rw [joinS, joinT, eGates, eBlock]

theorem execute_block_code (s : Cpu) : execute block_code s = runBlock s := by
  unfold block_code runBlock
  rw [execute_append_public, execute_append_public, multiply_code_run]

theorem execute_full_program (s : Cpu) (n : Nat) : execute (fullProgram n) s = runFullBlocks s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fullProgram, fullCycleCode, execute_append_public, execute_block_code, ih, runFullBlocks, runFullCycle]
    rfl

set_option maxRecDepth 8192 in
theorem full_blocks_public {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (pcS : s.rip = base + 0x2b#64) (pcT : t.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (liveS : s.ms = none) (liveT : t.ms = none)
    (src : s.regs.get .rdx = t.regs.get .rdx) (n : Nat)
    (lenS : 16 * n ≤ (count s).toNat) (lenT : 16 * n ≤ (count t).toNat)
    (pathS : Replay base a s (fullProgram n) left outS)
    (pathT : Replay base b t (fullProgram n) right outT) : left = right := by
  induction n generalizing left right outS outT with
  | zero => cases pathS; cases pathT; rfl
  | succ n ih =>
    obtain ⟨aS, bS, joinS, prefixS, cycleS⟩ := pathS.split (front := fullProgram n) (back := fullCycleCode)
    obtain ⟨aT, bT, joinT, prefixT, cycleT⟩ := pathT.split (front := fullProgram n) (back := fullCycleCode)
    have enoughS : 16 * n ≤ (count s).toNat := by omega
    have enoughT : 16 * n ≤ (count t).toNat := by omega
    have ePrefix := ih enoughS enoughT prefixS prefixT
    rw [execute_full_program] at cycleS cycleT
    have progressS := full_blocks_progress pcS targets liveS n enoughS
    have progressT := full_blocks_progress pcT targets liveT n enoughT
    have atS : 16 ≤ (count (runFullBlocks s n)).toNat := by rw [progressS.remaining]; omega
    have atT : 16 ≤ (count (runFullBlocks t n)).toNat := by rw [progressT.remaining]; omega
    have nextSrc : (runFullBlocks s n).regs.get .rdx = (runFullBlocks t n).regs.get .rdx := by
      rw [progressS.cursor, progressT.cursor, src]
    have eCycle := full_cycle_public (progressS.pc.trans pcS) (progressT.pc.trans pcT) targets
      progressS.live progressT.live atS atT nextSrc cycleS cycleT
    rw [joinS, joinT, ePrefix, eCycle]

#print axioms full_blocks_public
end AES128GHASH.X86_64
