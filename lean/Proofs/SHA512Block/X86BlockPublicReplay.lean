import Proofs.SHA512Block.X86CompressionReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def blockObservation : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s => (s.rip, i, (localAccesses s i).getD []) :: blockObservation rest (step i s)

theorem blockReplay_observed {base auth s out code events} (path : BlockReplay base auth s code events out) :
    events = blockObservation code s := by
  induction path with
  | nil => rfl
  | step _ _ _ reads _ _ ih => simp only [blockObservation, reads, Option.getD_some, ih]

theorem blockReplay_fragmentObserved {base auth s code} (place : FragmentPlacement base auth s code) :
    BlockReplay base auth s code (blockObservation code s) (run code s) := by
  obtain ⟨_, path⟩ := fragment_replays place
  exact blockReplay_observed path ▸ path

theorem blockReplay_matched {base a b s t code}
    (ps : FragmentPlacement base a s code) (pt : FragmentPlacement base b t code)
    (same : blockObservation code s = blockObservation code t) :
    ∃ es, BlockReplay base a s code es (run code s) ∧ BlockReplay base b t code es (run code t) :=
  ⟨_, blockReplay_fragmentObserved ps, same.symm ▸ blockReplay_fragmentObserved pt⟩

def unpackEvents (pc src dst : Val) : List Event :=
  [(pc, unpackWord[0]!, [⟨false, src, 8⟩]), (pc + 4#64, unpackWord[1]!, []),
    (pc + 7#64, unpackWord[2]!, [⟨true, dst, 8⟩])]

set_option maxRecDepth 8192 in
theorem unpackWord_observed (s : Cpu) (live : s.ms = none) :
    blockObservation unpackWord s = unpackEvents s.rip (readAddress s) (writeAddress s) := by
  let a := step unpackWord[0]! s
  let b := step unpackWord[1]! a
  have first : a = {s with regs := s.regs.set .rax (s.mem.readSize .q (readAddress s)), rip := s.rip + 4#64} :=
    unpackLoad_step s live
  have after : a.ms = none := (congrArg Cpu.ms first).trans live
  have second : b = {a with regs := a.regs.set .rax (Arm64.rev64 (a.regs.get .rax)), rip := a.rip + 3#64} :=
    unpackSwap_step a after
  have aw := congrArg Cpu.rip first
  have bw := congrArg Cpu.rip second
  have dst : writeAddress b = writeAddress s := by
    rw [second, first]
    simp [writeAddress, indexedAddress, Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_ne, Regs.set_set_same]
  have read : (localAccesses s unpackWord[0]!).getD [] = [⟨false, readAddress s, 8⟩] := rfl
  have write : (localAccesses b unpackWord[2]!).getD [] = [⟨true, writeAddress b, 8⟩] := rfl
  change [(s.rip, unpackWord[0]!, (localAccesses s unpackWord[0]!).getD []), (a.rip, unpackWord[1]!, []),
    (b.rip, unpackWord[2]!, (localAccesses b unpackWord[2]!).getD [])] = _
  rw [read, write, dst]
  rw [show a.rip = _ from aw, show b.rip = _ from bw, show a.rip = _ from aw, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem indexLatch_observed (limit delta : Val) {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation (indexLatch limit delta) s = blockObservation (indexLatch limit delta) t := by
  let inc : Instr := ⟨.un .inc .q (.reg .rbp), 3⟩
  let cmp : Instr := ⟨.bin .cmp .q (.reg .rbp) (.imm limit), 4⟩
  have positions (u : Cpu) (live : u.ms = none) :
      (step inc u).rip = u.rip + 3#64 ∧ (step cmp (step inc u)).rip = u.rip + 7#64 := by
    have entered : (step inc u).rip = u.rip + 3#64 ∧ (step inc u).ms = none := by
      simp [inc, step, Cpu.stopped, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
        Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, Flags.addResult]
    refine ⟨entered.1, ?_⟩
    have compared (v : Cpu) (awake : v.ms = none) : (step cmp v).rip = v.rip + 4#64 := by
      simp [cmp, step, Cpu.stopped, awake, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]
    rw [compared _ entered.2, entered.1, BitVec.add_assoc]
    rfl
  have hs := positions s ls
  have ht := positions t lt
  change [(s.rip, inc, []), ((step inc s).rip, cmp, []), ((step cmp (step inc s)).rip, _, [])] =
    [(t.rip, inc, []), ((step inc t).rip, cmp, []), ((step cmp (step inc t)).rip, _, [])]
  rw [hs.1, hs.2, ht.1, ht.2, pc]

structure PublicUnpackAddresses (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  source : s.regs.get .rsi = t.regs.get .rsi

set_option maxRecDepth 8192 in
theorem unpack_linkedReplayPublic_count {base a b s t} (readyS : UnpackInput s) (readyT : UnpackInput t)
    (same : PublicUnpackAddresses s t) (n : Nat) (bound : n ≤ 16)
    (ps : ∀ i < n, FragmentPlacement base a (unpackRun s i) unpackWord ∧
      FragmentPlacement base a (run unpackWord (unpackRun s i)) unpackWordLatch)
    (pt : ∀ i < n, FragmentPlacement base b (unpackRun t i) unpackWord ∧
      FragmentPlacement base b (run unpackWord (unpackRun t i)) unpackWordLatch) :
    ∃ code es, BlockReplay base a s code es (unpackRun s n) ∧ BlockReplay base b t code es (unpackRun t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, priorS, priorT, count⟩ := ih (by omega) (fun i hi => ps i (by omega)) (fun i hi => pt i (by omega))
    have vs := unpackRun_effect s readyS n (by omega)
    have vt := unpackRun_effect t readyT n (by omega)
    have pc := vs.pc.trans ((congrArg (· + (if n = 16 then 20#64 else 0#64)) same.pc).trans vt.pc.symm)
    have src : readAddress (unpackRun s n) = readAddress (unpackRun t n) := by
      rw [indexed_read, indexed_read, vs.source, vt.source, vs.index, vt.index, same.source]
    have dst : writeAddress (unpackRun s n) = writeAddress (unpackRun t n) := by
      rw [indexed_write, indexed_write, vs.stack, vt.stack, vs.index, vt.index, same.stack]
    have observed : blockObservation unpackWord (unpackRun s n) = blockObservation unpackWord (unpackRun t n) := by
      rw [unpackWord_observed _ vs.ready, unpackWord_observed _ vt.ready, pc, src, dst]
    obtain ⟨_, loadS, loadT⟩ := blockReplay_matched (ps n (by omega)).1 (pt n (by omega)).1 observed
    have loadedS := unpackWord_effect (unpackRun s n) vs.ready
    have loadedT := unpackWord_effect (unpackRun t n) vt.ready
    have latchPC := loadedS.pc.trans ((congrArg (· + 11#64) pc).trans loadedT.pc.symm)
    have tail : blockObservation unpackWordLatch (run unpackWord (unpackRun s n)) =
        blockObservation unpackWordLatch (run unpackWord (unpackRun t n)) := by
      rw [unpackLatch_same]
      exact indexLatch_observed 16#64 (-20#64) loadedS.live loadedT.live latchPC
    obtain ⟨_, latchS, latchT⟩ := blockReplay_matched (ps n (by omega)).2 (pt n (by omega)).2 tail
    refine ⟨_, _, (priorS.append loadS).append latchS, (priorT.append loadT).append latchT, ?_⟩
    have body : unpackWord.length + unpackWordLatch.length ≤ 16 := by decide +kernel
    simp only [List.length_append, loadS.event_count, latchS.event_count]
    omega

set_option maxRecDepth 8192 in
theorem unpack_linkedReplayPublic {base a b s t} (readyS : UnpackInput s) (readyT : UnpackInput t)
    (same : PublicUnpackAddresses s t) (n : Nat) (bound : n ≤ 16)
    (ps : ∀ i < n, FragmentPlacement base a (unpackRun s i) unpackWord ∧
      FragmentPlacement base a (run unpackWord (unpackRun s i)) unpackWordLatch)
    (pt : ∀ i < n, FragmentPlacement base b (unpackRun t i) unpackWord ∧
      FragmentPlacement base b (run unpackWord (unpackRun t i)) unpackWordLatch) :
    ∃ code es, BlockReplay base a s code es (unpackRun s n) ∧ BlockReplay base b t code es (unpackRun t n) := by
  obtain ⟨code, es, a', b', _⟩ := unpack_linkedReplayPublic_count readyS readyT same n bound ps pt
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
