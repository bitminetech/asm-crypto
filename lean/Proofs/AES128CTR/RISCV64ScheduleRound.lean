import Proofs.AES128CTR.RISCV64SchedulePack

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def enterScheduleSlot (s : CPU) : CPU := scheduleCall.step (runDecoded scheduleMode (scheduleStaged s))
def executeScheduleRound (s : CPU) : CPU := runDecoded scheduleLatch (executeBitslice (enterScheduleSlot s))

private theorem schedule_mode_effect (s : CPU) : runDecoded scheduleMode s =
    (s.advance 8).put 11#5 (s.pc + 0x1000#64 + 0x19a#64) := by
  let hi := (s.advance 4).put 11#5 (s.pc + 0x1000#64)
  change (hi.advance 4).put 11#5 (hi.reg 11#5 + 0x19a#64) = _
  rw [show hi.reg 11#5 = s.pc + 0x1000#64 by dsimp [hi]; rw [Crypto.RISCV64.reg_put]; rfl]
  simp [hi, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

attribute [local irreducible] scheduleStaged

set_option maxRecDepth 8192 in
private theorem schedule_call_state (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0xba) :
    enterScheduleSlot s = {((scheduleStaged s).put 11#5 (bitsliceDirectionAddress base false)).put 1#5 (expandPC base 0xfa) with
      pc := base + BitVec.ofNat 64 bitsliceOffset} := by
  let staged := scheduleStaged s
  have position : staged.pc = s.pc + 52#64 := (stage_schedule_round_effect s).2.2.1
  have atMode : staged.pc = expandPC base 0xee := by rw [position, pc]; exact expand_pc_plus base 0xba 52
  have atCall : (staged.advance 8).pc = expandPC base 0xf6 := by
    rw [Crypto.RISCV64.pc_advance, atMode]
    exact expand_pc_plus base 0xee 8
  have resume : (staged.advance 8).pc + 4#64 = expandPC base 0xfa := by rw [atCall]; exact expand_pc_plus base 0xf6 4
  have target : (staged.advance 8).pc + 0x2ca#64 = base + BitVec.ofNat 64 bitsliceOffset := by
    rw [atCall, expandPC, BitVec.add_assoc]
    rfl
  have mode : staged.pc + 0x1000#64 + 0x19a#64 = bitsliceDirectionAddress base false := by
    rw [atMode, expandPC, bitsliceDirectionAddress, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  unfold enterScheduleSlot scheduleCall
  rw [schedule_mode_effect, mode, aes_call_effect]
  change {((staged.advance 8).put 11#5 (bitsliceDirectionAddress base false)).put 1#5 ((staged.advance 8).pc + 4#64) with
    pc := (staged.advance 8).pc + 0x2ca#64} = {((staged.put 11#5 (bitsliceDirectionAddress base false)).put 1#5 (expandPC base 0xfa)) with
      pc := base + BitVec.ofNat 64 bitsliceOffset}
  rw [resume, target]
  generalize staged = start
  rfl

private theorem reg_with_pc (s : CPU) (pc : BitVec 64) (r : Reg) : ({s with pc := pc}).reg r = s.reg r := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
theorem schedule_call_effect (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0xba) :
    let entry := enterScheduleSlot s
    entry.reg 10#5 = scheduleSlot s ∧ entry.reg 11#5 = bitsliceDirectionAddress base false ∧ entry.reg 1#5 = expandPC base 0xfa ∧
    entry.pc = base + BitVec.ofNat 64 bitsliceOffset ∧
    entry.mem = writeWords s.mem (scheduleSlot s) (scheduleLanes s) 8 ∧
    (∀ r : Reg, r ≠ 1#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → r ≠ 11#5 → entry.reg r = s.reg r) := by
  let staged := scheduleStaged s
  let entry := enterScheduleSlot s
  let args := (staged.put 11#5 (bitsliceDirectionAddress base false)).put 1#5 (expandPC base 0xfa)
  have shape : entry = {args with pc := base + BitVec.ofNat 64 bitsliceOffset} := schedule_call_state base s pc
  have reg (r : Reg) : entry.reg r = args.reg r := by rw [shape]; exact reg_with_pc args _ r
  obtain ⟨mem, point, _, keeps⟩ := stage_schedule_round_effect s
  have memory : entry.mem = writeWords s.mem (scheduleSlot s) (scheduleLanes s) 8 := by
    rw [shape]
    exact mem
  refine ⟨?_, ?_, ?_, congrArg CPU.pc shape, memory, ?_⟩
  · change entry.reg 10#5 = _
    rw [reg]
    simpa (config := {decide := true}) [args, Crypto.RISCV64.reg_put] using point
  · change entry.reg 11#5 = _
    rw [reg]
    simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · change entry.reg 1#5 = _
    rw [reg]
    simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · intro r link temp low high target mode
    change entry.reg r = _
    rw [reg]
    by_cases z : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero args).trans (Crypto.RISCV64.reg_zero s).symm
    · simpa [args, Crypto.RISCV64.reg_put, z, link, mode] using keeps r temp low high target

private theorem schedule_latch_branch (s : CPU) :
    (scalar (.branch .ltu 19 6 (-68#64)) 4).step s =
      if BitVec.ult (s.reg 19#5) (s.reg 6#5) then {s with pc := s.pc + (-68#64)} else s.advance 4 := rfl

private theorem schedule_branch_register (s : CPU) (r : Reg) :
    ((scalar (.branch .ltu 19 6 (-68#64)) 4).step s).reg r = s.reg r := by
  rw [schedule_latch_branch]
  split
  · exact reg_with_pc s _ r
  · exact Crypto.RISCV64.reg_advance s 4 r

set_option maxRecDepth 8192 in
theorem schedule_latch_effect (base : BitVec 64) (s : CPU) (n : Fin 11)
    (pc : s.pc = expandPC base 0xfa) (index : s.reg 19#5 = BitVec.ofNat 64 n.val) :
    let out := runDecoded scheduleLatch s
    out.reg 19#5 = BitVec.ofNat 64 (n.val + 1) ∧ out.mem = s.mem ∧
    (∀ r : Reg, r ≠ 6#5 → r ≠ 19#5 → out.reg r = s.reg r) ∧
    out.pc = expandPC base (if n.val + 1 < 11 then 0xba else 0x102) := by
  let next := BitVec.ofNat 64 (n.val + 1)
  let ready := (((s.advance 2).put 19#5 next).advance 2).put 6#5 11#64
  have newIndex : s.reg 19#5 + 1#64 = next := by rw [index, ← BitVec.ofNat_add]
  have setup : runDecoded (scheduleLatch.take 2) s = ready := by
    change (((s.advance 2).put 19#5 (s.reg 19#5 + 1#64)).advance 2).put 6#5 11#64 = _
    rw [newIndex]
  have shape : runDecoded scheduleLatch s = (scalar (.branch .ltu 19 6 (-68#64)) 4).step ready := by
    change (scalar (.branch .ltu 19 6 (-68#64)) 4).step (runDecoded (scheduleLatch.take 2) s) = _
    rw [setup]
  have newReg : ready.reg 19#5 = next := by simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have limit : ready.reg 6#5 = 11#64 := by simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have beforeBranch : ready.pc = expandPC base 0xfe := by
    simp only [ready, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, expand_pc_plus]
  have jumpsBack : ready.pc + (-68#64) = expandPC base 0xba := by
    rw [beforeBranch, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have compare : BitVec.ult next 11#64 = decide (n.val + 1 < 11) := by fin_cases n <;> decide +kernel
  have branch : (runDecoded scheduleLatch s).pc = expandPC base (if n.val + 1 < 11 then 0xba else 0x102) := by
    rw [shape, schedule_latch_branch, newReg, limit, compare]
    by_cases more : n.val + 1 < 11
    · simp only [more, decide_true, if_true]
      exact jumpsBack
    · simp [more, beforeBranch, expand_pc_plus]
  refine ⟨?_, ?_, ?_, branch⟩
  · rw [shape, schedule_branch_register]
    exact newReg
  · rw [shape, schedule_latch_branch]
    split <;> rfl
  · intro r a b
    have keep : ready.reg r = s.reg r := by
      by_cases z : r = 0#5
      · subst r
        rfl
      · simp [ready, Crypto.RISCV64.reg_put, z, a, b]
    rw [shape, schedule_branch_register]
    exact keep

structure ScheduleBitsliceAccess (s : CPU) : Prop where
  apart : BitsliceLeafSeparation (enterScheduleSlot s)
  direction : let ready := enterScheduleSlot s
    ready.mem.read64 (ready.reg 11#5) = 0#64

structure ScheduleRoundProgress (base : BitVec 64) (s out : CPU) (n : Fin 11) : Prop where
  data : readPlanesAt out (scheduleSlot s) = bitslice (fun i => scheduleLanes s i.val)
  index : out.reg 19#5 = BitVec.ofNat 64 (n.val + 1)
  stack : out.reg 2#5 = s.reg 2#5
  schedule : out.reg 18#5 = s.reg 18#5
  pc : out.pc = expandPC base (if n.val + 1 < 11 then 0xba else 0x102)
  frame : ∀ p, 64 ≤ (p - scheduleSlot s).toNat → 16 ≤ (p - leafStack s).toNat → out.mem.cells p = s.mem.cells p

attribute [local irreducible] executeBitslice enterScheduleSlot runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem schedule_round_effect (base : BitVec 64) (s : CPU) (n : Fin 11) (aligned : base.toNat % 2 = 0)
    (pc : s.pc = expandPC base 0xba) (index : s.reg 19#5 = BitVec.ofNat 64 n.val)
    (access : ScheduleBitsliceAccess s) : ScheduleRoundProgress base s (executeScheduleRound s) n := by
  let entry := enterScheduleSlot s
  let packed := executeBitslice entry
  let out := executeScheduleRound s
  obtain ⟨data, mode, link, _, memory, kept⟩ := schedule_call_effect base s pc
  obtain ⟨written, cursor, stack, _, _⟩ := bitslice_leaf_effect entry access.apart
  have entryReg (r : Reg) (a : r ≠ 1#5) (b : r ≠ 5#5) (c : r ≠ 6#5) (d : r ≠ 7#5) (e : r ≠ 10#5) (f : r ≠ 11#5) :
      entry.reg r = s.reg r := kept r a b c d e f
  have returnAddress : packed.pc = expandPC base 0xfa := by
    rw [show packed.pc = _ from cursor, link]
    exact aligned_link _ (expand_return_even base _ aligned (by decide))
  have current : packed.reg 19#5 = BitVec.ofNat 64 n.val :=
    (bitslice_keeps_saved_reg entry _ (Or.inr (Or.inl rfl))).trans
      ((entryReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans index)
  obtain ⟨next, outMem, finalReg, latchPC⟩ := schedule_latch_effect base packed n returnAddress current
  have stored : (fun i : Fin 8 => entry.mem.read64 (laneAddress entry i)) = fun i => scheduleLanes s i.val := by
    funext i
    unfold laneAddress
    rw [show entry.mem = _ from memory, show entry.reg 10#5 = _ from data]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  let lanes := bitslice (fun i : Fin 8 => scheduleLanes s i.val)
  have memoryLayout : packed.mem = writeWords (leafMemory entry) (scheduleSlot s) (fun i => lanes (Fin.ofNat 8 i)) 8 := by
    rw [show packed.mem = _ from written, show entry.reg 10#5 = _ from data, show entry.mem.read64 (entry.reg 11#5) = 0#64 from access.direction,
      if_pos rfl, stored, write_lanes_agree]
  have sp : entry.reg 2#5 = s.reg 2#5 := entryReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change ScheduleRoundProgress base s out n
  refine ⟨?_, next, (finalReg _ (by decide) (by decide)).trans (stack.trans sp), ?_, latchPC, ?_⟩
  · funext i
    unfold readPlanesAt
    rw [show out.mem = _ from outMem, memoryLayout]
    have word := writeWords_word (leafMemory entry) (scheduleSlot s) (fun j => lanes (Fin.ofNat 8 j)) 8 i.val i.isLt (by decide)
    dsimp only at word
    rw [show Fin.ofNat 8 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at word
    exact word
  · exact (finalReg _ (by decide) (by decide)).trans ((bitslice_keeps_s2 entry).trans
      (entryReg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  · intro p ground frame
    have saveAway : 16 ≤ (p - leafStack entry).toNat := by rw [leafStack, sp]; exact frame
    have before := writeWords_outside s.mem (scheduleSlot s) (scheduleLanes s) 8 p ground
    rw [show out.mem = _ from outMem, memoryLayout, writeWords_outside _ _ _ _ _ ground, leafMemory,
      writeWords_outside _ _ _ _ _ saveAway, show entry.mem = _ from memory]
    exact before

end Crypto.AES128CTR.RISCV64
