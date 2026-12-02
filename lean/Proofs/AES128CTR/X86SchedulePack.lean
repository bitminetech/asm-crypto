import Proofs.AES128CTR.X86ExpandEntry
import Proofs.AES128CTR.X86Fragments

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect DataPermitted)

private def scheduleShift (r : GPR) (size : BitVec 8) : Instr := ⟨.shift .shl .q (.reg r) (.imm8 size), 4⟩
private def keyWordLoad (r : GPR) (offset : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.reg r) (.mem {base := some .rsp, index := some .rax, disp := offset}), width⟩

def scheduleLoadWords : List Instr :=
  [move .rax .r12, scheduleShift .rax 4, keyWordLoad .rcx 0#64 4, keyWordLoad .rdx 8#64 5]

def scheduleSlotArguments : List Instr :=
  [move .rdi .r12, scheduleShift .rdi 6, ⟨.bin .add .q (.reg .rdi) (.reg .rbp), 3⟩]

def scheduleStoreLane (i : Fin 8) : Instr :=
  ⟨.mov .q (.mem {base := some .rdi, disp := BitVec.ofNat 64 (8 * i.val)})
    (.reg (if i.val % 2 = 0 then .rcx else .rdx)), if i.val = 0 then 3 else 4⟩

def scheduleStoreLanes : List Instr := (List.finRange 8).map scheduleStoreLane

def schedulePackCode : List Instr := scheduleLoadWords ++ scheduleSlotArguments ++ scheduleStoreLanes
def scheduleIndexReset : Instr := ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩
def scheduleForwardArgs : Instr := ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
def scheduleForwardCall : Instr := ⟨.call (.rel 0x194#64), 5⟩
def scheduleLatch : List Instr :=
  [⟨.un .inc .q (.reg .r12), 3⟩, ⟨.bin .cmp .q (.reg .r12) (.imm 11#64), 4⟩, ⟨.jcc .b (-73#64), 2⟩]

theorem schedule_pack_code_bound :
    expandInstructions[45]?.bind decodeChunk = some scheduleIndexReset ∧
    ((expandInstructions.drop 46).take 15).mapM decodeChunk = some schedulePackCode ∧
    ((expandInstructions.drop 61).take 2).mapM decodeChunk = some [scheduleForwardArgs, scheduleForwardCall] ∧
    ((expandInstructions.drop 63).take 3).mapM decodeChunk = some scheduleLatch := by
  decide +kernel

def scheduleRawBase (s : Cpu) : Val := s.regs.get .rsp + (s.regs.get .r12 <<< 4)
def scheduleSlot (s : Cpu) : Val := s.regs.get .rbp + (s.regs.get .r12 <<< 6)

def scheduleRawLanes (s : Cpu) : Words := fun i =>
  s.mem.readSize .q (scheduleRawBase s + (if i.val % 2 = 0 then 0#64 else 8#64))

private theorem read_indexed_word (s : Cpu) (r : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    step (keyWordLoad r off width) s = {s with
      regs := s.regs.set r (s.mem.readSize .q (s.regs.get .rsp + s.regs.get .rax + off))
      rip := s.rip + BitVec.ofNat 64 width} := by
  rw [keyWordLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [Ea.addr, Ea.offset, Scale.toVal, Value.writeView_q]

theorem key_load_effect (s : Cpu) (live : s.ms = none) :
    execute scheduleLoadWords s = {s with
      regs := ((s.regs.set .rax (s.regs.get .r12 <<< 4)).set .rcx (s.mem.readSize .q (scheduleRawBase s))).set .rdx
        (s.mem.readSize .q (scheduleRawBase s + 8#64))
      flags := Flags.shiftFlags .shl .q (s.regs.get .r12) (s.regs.get .r12 <<< 4) 4
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 3}
      rip := s.rip + 16#64} := by
  simp only [scheduleLoadWords, execute, List.foldl_cons, List.foldl_nil, scheduleShift]
  rw [move_effect _ _ _ live, step_shift_reg_nonzero .shl .q .rax _ (by exact live) (by decide)]
  simp (config := {decide := true}) only [Flags.shiftCount, Cpu.getReg, Value.writeView_q, Value.trunc_q,
    Regs.get_set_same]
  rw [read_indexed_word _ .rcx 0#64 4 (by exact live), read_indexed_word _ .rdx 8#64 5 (by exact live)]
  simp (config := {decide := true}) [scheduleRawBase, Regs.get_set_ne, BitVec.add_assoc, Regs.set_set_same]

theorem slot_arguments_effect (s : Cpu) (live : s.ms = none) :
    let out := execute scheduleSlotArguments s
    out.regs = s.regs.set .rdi (scheduleSlot s) ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 10#64 := by
  simp only [scheduleSlotArguments, scheduleShift, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ live, step_shift_reg_nonzero .shl .q .rdi _ (by exact live) (by decide),
    step_add_reg_reg .q .rdi .rbp (by exact live)]
  simp (config := {decide := true}) [scheduleSlot, Flags.shiftCount, Cpu.getReg, Value.writeView_q,
    Value.trunc_q, Flags.addResult, Regs.get_set_ne, Regs.set_set_same, live, BitVec.add_comm]
  calc
    3#64 + (4#64 + (s.rip + 3#64)) = s.rip + (3#64 + (4#64 + 3#64)) := by ac_rfl
    _ = s.rip + 10#64 := rfl

private def scheduleLaneWord (s : Cpu) (i : Fin 8) : Val := s.regs.get (if i.val % 2 = 0 then .rcx else .rdx)

private theorem schedule_store_effect (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    step (scheduleStoreLane i) s = {s with
      mem := s.mem.writeSize .q (laneAddress (s.regs.get .rdi) i) (scheduleLaneWord s i)
      rip := s.rip + BitVec.ofNat 64 (if i.val = 0 then 3 else 4)} := by
  rw [scheduleStoreLane, step_mov_mem_reg _ _ _ live rfl]
  simp [scheduleLaneWord, Ea.addr, Ea.offset, laneAddress, Cpu.getReg, Value.trunc_q, BitVec.add_comm]

private theorem schedule_store_sequence (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none) :
    let out := execute (indices.map scheduleStoreLane) s
    out.mem = writeLanes s.mem (s.regs.get .rdi) (scheduleLaneWord s) indices ∧ out.regs = s.regs ∧
    out.ms = none ∧ out.rip = s.rip + BitVec.ofNat 64 ((indices.map fun i => if i.val = 0 then 3 else 4).sum) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, live, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := step (scheduleStoreLane i) s
    have instruction : next = _ := schedule_store_effect s i live
    have still : next.ms = none := (congrArg Cpu.ms instruction).trans live
    obtain ⟨memory, regs, active, pc⟩ := ih next still
    have kept : next.regs = s.regs := by rw [instruction]
    change (execute (tail.map scheduleStoreLane) next).mem = _ ∧
      (execute (tail.map scheduleStoreLane) next).regs = _ ∧ (execute (tail.map scheduleStoreLane) next).ms = none ∧
      (execute (tail.map scheduleStoreLane) next).rip = _
    refine ⟨?_, regs.trans kept, active, ?_⟩
    · rw [memory, show next.mem = _ from congrArg Cpu.mem instruction, kept]
      have words : scheduleLaneWord next = scheduleLaneWord s := by funext j; unfold scheduleLaneWord; rw [kept]
      rw [words]
      rfl
    · rw [pc, show next.rip = _ from congrArg Cpu.rip instruction, List.map_cons, List.sum_cons, BitVec.ofNat_add,
        BitVec.add_assoc]

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

set_option maxRecDepth 8192 in
theorem stage_schedule_round_effect (s : Cpu) (live : s.ms = none) :
    let out := execute schedulePackCode s
    out.mem = writeLanes s.mem (scheduleSlot s) (scheduleRawLanes s) (List.finRange 8) ∧
    out.regs.get .rdi = scheduleSlot s ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → out.regs.get r = s.regs.get r) ∧
    out.rip = s.rip + 57#64 ∧ out.ms = none := by
  let loaded := execute scheduleLoadWords s
  let prepared := execute scheduleSlotArguments loaded
  have formula : loaded = _ := key_load_effect s live
  have active : loaded.ms = none := (congrArg Cpu.ms formula).trans live
  obtain ⟨args, memory, ok, position⟩ := slot_arguments_effect loaded active
  obtain ⟨mem, regs, active', pc⟩ := schedule_store_sequence prepared (List.finRange 8) ok
  have ptr : scheduleSlot loaded = scheduleSlot s := by
    rw [formula]
    simp (config := {decide := true}) [scheduleSlot, Regs.get_set_ne]
  have chosen : prepared.regs.get .rdi = scheduleSlot s := by
    rw [args, Regs.get_set_same, ptr]
  have words : scheduleLaneWord prepared = scheduleRawLanes s := by
    funext i
    unfold scheduleLaneWord scheduleRawLanes
    rw [args, formula]
    by_cases even : i.val % 2 = 0 <;> simp (config := {decide := true}) [even, Regs.get_set_ne]
  dsimp only [schedulePackCode]
  rw [execute_append, execute_append]
  refine ⟨?_, ?_, ?_, ?_, active'⟩
  · rw [show (execute scheduleStoreLanes prepared).mem = _ from mem, words, chosen, memory, formula]
  · rw [show (execute scheduleStoreLanes prepared).regs = _ from regs, chosen]
  · intro r a b c d
    rw [show (execute scheduleStoreLanes prepared).regs = _ from regs, args, formula,
      Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ a.symm]
  · rw [show (execute scheduleStoreLanes prepared).rip = _ from pc, position, formula, BitVec.add_assoc, BitVec.add_assoc]
    rfl

private theorem schedule_load_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (low : DataPermitted a ⟨false, scheduleRawBase s, 8⟩)
    (high : DataPermitted a ⟨false, scheduleRawBase s + 8#64, 8⟩) :
    DataGrants a scheduleLoadWords s := by
  let moved := step (move .rax .r12) s
  let shifted := step (scheduleShift .rax 4) moved
  let loaded := step (keyWordLoad .rcx 0#64 4) shifted
  have movedLive : moved.ms = none := by rw [show moved = _ from move_effect _ _ _ live]; exact live
  have formula := step_shift_reg_nonzero (len := 4) .shl .q .rax 4 movedLive (by decide)
  have shiftedLive : shifted.ms = none := (congrArg Cpu.ms formula).trans movedLive
  have shiftStack : shifted.regs.get .rsp = s.regs.get .rsp := by
    rw [show shifted = _ from formula, show moved = _ from move_effect _ _ _ live]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have shiftOffset : shifted.regs.get .rax = s.regs.get .r12 <<< 4 := by
    rw [show shifted = _ from formula, Regs.get_set_same, show moved = _ from move_effect _ _ _ live]
    simp [Regs.get_set_same, Flags.shiftCount, Cpu.getReg, Value.writeView_q, Value.trunc_q]
  have loadEq := read_indexed_word shifted .rcx 0#64 4 shiftedLive
  have loadStack : loaded.regs.get .rsp = s.regs.get .rsp := by
    rw [show loaded = _ from loadEq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    exact shiftStack
  have loadOffset : loaded.regs.get .rax = s.regs.get .r12 <<< 4 := by
    rw [show loaded = _ from loadEq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax)]
    exact shiftOffset
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[⟨false, scheduleRawBase s, 8⟩], ?_, ?_⟩,
    ⟨[⟨false, scheduleRawBase s + 8#64, 8⟩], ?_, ?_⟩, True.intro⟩
  · change ctrAccesses shifted (keyWordLoad .rcx 0#64 4) = _
    simp [ctrAccesses, keyWordLoad, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, Scale.toVal, shiftStack, shiftOffset, scheduleRawBase]
  · intro e has
    obtain rfl := List.mem_singleton.mp has
    exact low
  · change ctrAccesses loaded (keyWordLoad .rdx 8#64 5) = _
    simp [ctrAccesses, keyWordLoad, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, Scale.toVal, loadStack, loadOffset, scheduleRawBase, BitVec.add_assoc]
  · intro e has
    obtain rfl := List.mem_singleton.mp has
    exact high

private theorem schedule_store_data (a : Authority) (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none)
    (grants : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩) :
    DataGrants a (indices.map scheduleStoreLane) s := by
  induction indices generalizing s with
  | nil => exact True.intro
  | cons i tail ih =>
    let next := step (scheduleStoreLane i) s
    have shape : next = _ := schedule_store_effect s i live
    have same : next.regs.get .rdi = s.regs.get .rdi := by rw [shape]
    have status : next.ms = none := (congrArg Cpu.ms shape).trans live
    refine ⟨⟨[⟨true, laneAddress (s.regs.get .rdi) i, 8⟩], ?_, ?_⟩, ih next status (fun j => by rw [same]; exact grants j)⟩
    · simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, scheduleStoreLane, dataAccesses,
        operandAccess, Ea.addr, Ea.offset, laneAddress, BitVec.add_comm]
    · intro e found
      obtain rfl := List.mem_singleton.mp found
      exact grants i

set_option maxRecDepth 8192 in
theorem schedule_pack_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (low : DataPermitted a ⟨false, scheduleRawBase s, 8⟩)
    (high : DataPermitted a ⟨false, scheduleRawBase s + 8#64, 8⟩)
    (grants : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (scheduleSlot s) i, 8⟩) :
    DataGrants a schedulePackCode s := by
  unfold schedulePackCode
  rw [data_grants_append, data_grants_append]
  refine ⟨⟨schedule_load_data a s live low high, ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩⟩, ?_⟩
  let loaded := execute scheduleLoadWords s
  let ready := execute scheduleSlotArguments loaded
  have formula : loaded = _ := key_load_effect s live
  have active : loaded.ms = none := (congrArg Cpu.ms formula).trans live
  obtain ⟨regs, _, running, _⟩ := slot_arguments_effect loaded active
  have slot : scheduleSlot loaded = scheduleSlot s := by
    rw [formula]
    simp (config := {decide := true}) [scheduleSlot, Regs.get_set_ne]
  have pointer : ready.regs.get .rdi = scheduleSlot s := by rw [regs, Regs.get_set_same, slot]
  rw [execute_append]
  exact schedule_store_data a ready (List.finRange 8) running (fun i => by rw [pointer]; exact grants i)

end Crypto.AES128CTR.X86_64
