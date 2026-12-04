import Proofs.AES128GHASH.X86.IOPaths
import Proofs.AES128GHASH.X86.Platform

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion_valid)

def bodyCode (n : Nat) : List Instr :=
  fullProgram (n / 16) ++ if n % 16 = 0 then [] else tailCode (n % 16)

def finishCode : List Instr := emptyGate ++ storeState ++ frameReturn

def callCode (n : Nat) : List Instr :=
  (frameEnter ++ loadState) ++ bodyCode n ++ finishCode

attribute [local irreducible] execute runBody runFullBlocks runTailCycle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem replay_call_body {base : Val} (call : Invocation base) :
    ∃ events, Replay base call.authority (openCall call.cpu) (bodyCode (count call.cpu).toNat) events
      (runBody (openCall call.cpu)) := by
  let s := call.cpu
  let frame := execute frameEnter s
  let opened := openCall s
  let size := (count s).toNat
  let n := size / 16
  let rem := size % 16
  let complete := runFullBlocks opened n
  have stack := frame_open s call.live
  have initial := load_state_effect frame stack.2.2.2.1
  have startPC : opened.rip = base + 0x2b#64 := by
    rw [show opened.rip = _ from initial.pc, show frame.rip = _ from stack.2.1, show s.rip = base from call.entry,
      BitVec.add_assoc]
    rfl
  have sp : opened.regs.get .rsp = (frameRegion s).base :=
    (initial.kept .rsp (by simp)).trans stack.1
  have source : opened.regs.get .rdx = s.regs.get .rdx :=
    (initial.kept .rdx (by simp)).trans (stack.2.2.2.2.2 .rdx (by decide))
  have length : count opened = count s :=
    (initial.kept .rcx (by simp)).trans (stack.2.2.2.2.2 .rcx (by decide))
  have df : opened.flags.df = false := initial.direction.trans (stack.2.2.2.2.1.trans call.direction)
  have split : size = 16 * n + rem := by dsimp [n, rem]; omega
  have enough : 16 * n ≤ (count opened).toNat := by rw [length]; change 16 * n ≤ size; omega
  have data : ReadWindow call.authority (s.regs.get .rdx) size :=
    fun i inside => call.sourceRead _ (caller_region_contains_offset _ call.sourceValid i inside)
  have fullData : ReadWindow call.authority (opened.regs.get .rdx) (16 * n) := by
    intro i fit
    rw [source]
    exact data i (by omega)
  obtain ⟨eOpen, openPath⟩ := replay_load_state call
  obtain ⟨eFull, full⟩ := replay_full_blocks startPC call.code (openPath.keeps_code call.code call.loaded)
    call.targets initial.live df n enough fullData
  have moved : FullProgress opened complete n := full_blocks_progress startPC call.targets initial.live n enough
  have left : (count complete).toNat = rem := by
    rw [moved.remaining, length]
    change size - 16 * n = rem
    omega
  by_cases noTail : rem = 0
  · refine ⟨eFull, ?_⟩
    unfold bodyCode runBody
    rw [length]
    change Replay base call.authority opened (fullProgram n ++ (if rem = 0 then [] else _)) eFull
      (if rem = 0 then complete else _)
    rw [if_pos noTail, if_pos noTail, List.append_nil]
    exact full
  · have short : rem < 16 := Nat.mod_lt _ (by decide)
    have len : count complete = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq
      rw [left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have stackHere : complete.regs.get .rsp = (frameRegion s).base :=
      (moved.frame .rsp (by simp [loopRegs])).trans sp
    have address (i : Nat) : complete.regs.get .rdx + BitVec.ofNat 64 i =
        s.regs.get .rdx + BitVec.ofNat 64 (16 * n + i) := by
      rw [moved.cursor, source, BitVec.add_assoc, ← BitVec.ofNat_add]
    have disjoint : ∀ i < rem, 16 ≤ (complete.regs.get .rdx + BitVec.ofNat 64 i - complete.regs.get .rsp).toNat := by
      intro i inside
      rw [address, stackHere]
      exact Nat.le_trans (by decide) (source_apart call (16 * n + i) (by change 16 * n + i < size; omega))
    have tailRead : ReadWindow call.authority (complete.regs.get .rdx) rem := by
      intro i within
      rw [address]
      exact data _ (by omega)
    have frameValid : (frameRegion s).Valid := stackRegion_valid _ _ call.stackSpace
    have scratchR : ReadWindow call.authority (complete.regs.get .rsp) 16 := by
      intro i within
      rw [stackHere]
      exact call.frameRead _ (caller_region_contains_offset _ frameValid i (by change i < 72; omega))
    have scratchW : WriteWindow call.authority (complete.regs.get .rsp) 16 := by
      intro i within
      rw [stackHere]
      exact call.frameWrite _ (caller_region_contains_offset _ frameValid i (by change i < 72; omega))
    obtain ⟨eTail, tail⟩ := replay_tail_cycle (moved.pc.trans startPC) call.code
      ((openPath.append full).keeps_code call.code call.loaded) call.targets moved.live (moved.direction.trans df)
      rem len (by omega) short disjoint tailRead scratchR scratchW
    refine ⟨eFull ++ eTail, ?_⟩
    unfold bodyCode runBody
    rw [length]
    change Replay base call.authority opened (fullProgram n ++ (if rem = 0 then [] else _)) _
      (if rem = 0 then complete else _)
    rw [if_neg noTail, if_neg noTail]
    exact full.append tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem replay_call {base : Val} (call : Invocation base) :
    ∃ events, Replay base call.authority call.cpu (callCode (count call.cpu).toNat) events (runCall call.cpu) := by
  let s := call.cpu
  let frame := execute frameEnter s
  let opened := openCall s
  let processed := runBody opened
  let last := execute emptyGate processed
  let written := execute storeState last
  obtain ⟨_, first⟩ := replay_load_state call
  obtain ⟨_, bodyPath⟩ := replay_call_body call
  have stack := frame_open s call.live
  have initial := load_state_effect frame stack.2.2.2.1
  have startPC : opened.rip = base + 0x2b#64 := by
    rw [show opened.rip = _ from initial.pc, show frame.rip = _ from stack.2.1, show s.rip = base from call.entry,
      BitVec.add_assoc]
    rfl
  have sp : opened.regs.get .rsp = (frameRegion s).base :=
    (initial.kept .rsp (by simp)).trans stack.1
  have source : opened.regs.get .rdx = s.regs.get .rdx :=
    (initial.kept .rdx (by simp)).trans (stack.2.2.2.2.2 .rdx (by decide))
  have length : count opened = count s :=
    (initial.kept .rcx (by simp)).trans (stack.2.2.2.2.2 .rcx (by decide))
  have df : opened.flags.df = false := initial.direction.trans (stack.2.2.2.2.1.trans call.direction)
  have apart : ∀ i < (count opened).toNat, 16 ≤ (opened.regs.get .rdx + BitVec.ofNat 64 i - opened.regs.get .rsp).toNat := by
    intro i within
    rw [length] at within
    rw [source, sp]
    exact Nat.le_trans (by decide) (source_apart call i within)
  have body : BodyResult opened processed := run_body_effect startPC call.targets initial.live df apart
  have go : processed.rip = base + 0x2b#64 := body.pc.trans startPC
  obtain ⟨_, gate⟩ := replay_empty_gate go call.code ((first.append bodyPath).keeps_code call.code call.loaded)
    call.targets body.live (body.df.trans df)
  obtain ⟨outPC, exit⟩ := gate_empty_case go call.targets body.live body.count
  have y : last.regs.get .rbp = s.regs.get .rdi :=
    (congrArg (fun r : Regs => r.get .rbp) exit.regs).trans
      ((body.regs .rbp (by simp [loopRegs])).trans (initial.remembered.trans (stack.2.2.2.2.2 .rdi (by decide))))
  have lastDf : last.flags.df = false := exit.direction.trans (body.df.trans df)
  obtain ⟨_, store⟩ := replay_store_state call last outPC
    ((first.append (bodyPath.append gate)).keeps_code call.code call.loaded) exit.live lastDf y
  have stored : StoredState last written := store_state_effect last exit.live
  have after : written.rip = base + 0xe6#64 := by rw [stored.pc, outPC, BitVec.add_assoc]; rfl
  have exitStack : written.regs.get .rsp = (frameRegion s).base :=
    (stored.kept .rsp (by decide) (by decide)).trans
      ((congrArg (fun r : Regs => r.get .rsp) exit.regs).trans ((body.regs .rsp (by simp [loopRegs])).trans sp))
  have returned : (execute frameReturn written).ms = none := (run_call_correct call).live
  obtain ⟨_, finish⟩ := replay_frame_return call written after
    ((first.append (bodyPath.append (gate.append store))).keeps_code call.code call.loaded)
    exitStack stored.live returned (stored.direction.trans lastDf)
  unfold callCode finishCode runCall finishCall
  simp only [List.append_assoc]
  exact ⟨_, first.append (bodyPath.append (gate.append (store.append finish)))⟩

#print axioms replay_call
end AES128GHASH.X86_64
