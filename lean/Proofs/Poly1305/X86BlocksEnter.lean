import Proofs.Poly1305.X86Blocks
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.Keccak256.WordFrame

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister savedBase pushedMemory)
open Crypto.Poly1305.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Keccak256 (wordAddress outside_word_of_distance)

def limb (s : Cpu) (i : Nat) : Word := s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i))

def enteredStack (s : Cpu) : Cpu :=
  let saved := saveSlots.foldl saveRegister s
  {saved with
    regs := saved.regs.set .rsp (stackFloor s)
    flags := Flags.sub .q (saved.regs.get .rsp) 24#64 saved.flags
    rip := saved.rip + 4#64}

def blocksCountWord (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .rdx)
def blocksPadWord (s : Cpu) : Word := s.mem.readSize .q (s.regs.get .rdx + 8#64)

def padLoaded (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rcx (blocksPadWord s), rip := s.rip + 4#64}

def padStored (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rcx), rip := s.rip + 5#64}

def entryMoves : List Instr :=
  [⟨.mov .q (.reg .rcx) (controlOperand 0#64), 3⟩,
   ⟨.mov .q (.reg .r8) (stateOperand 0#64), 3⟩,
   ⟨.mov .q (.reg .r9) (stateOperand 8#64), 4⟩,
   ⟨.mov .q (.reg .r10) (stateOperand 16#64), 4⟩,
   ⟨.mov .q (.reg .r11) (stateOperand 24#64), 4⟩,
   ⟨.mov .q (.reg .rbx) (stateOperand 32#64), 4⟩,
   ⟨.mov .q (.reg .rbp) (stateOperand 40#64), 4⟩]

def saveAndReserve : List Instr :=
  saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 24#64), 4⟩]

def padStore : Instr := ⟨.mov .q (.mem (fromReg .rsp 16#64)) (.reg .rcx), 5⟩

theorem blocks_enter_partition : blocksEnter = saveAndReserve ++ loadPad :: padStore :: entryMoves := rfl

private theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

theorem entered_live (s : Cpu) : (enteredStack s).ms = s.ms :=
  Crypto.HMACSHA256.X86_64.entered_frame_live .entry s

theorem entered_pc (s : Cpu) : (enteredStack s).rip = s.rip + 14#64 :=
  Crypto.HMACSHA256.X86_64.entered_frame_pc .entry s

theorem entered_reg (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (enteredStack s).regs.get r = s.regs.get r := by
  let saved := saveSlots.foldl saveRegister s
  change (saved.regs.set .rsp (stackFloor s)).get r = _
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have same := Crypto.HMACSHA256.X86_64.entered_frame_register .entry s r other
  simpa only [Crypto.HMACSHA256.X86_64.enteredFrame, Crypto.HMACSHA256.X86_64.reserveFrame,
    Regs.get_set_ne _ _ _ _ (Ne.symm other)] using same

theorem entered_mem (s : Cpu) : (enteredStack s).mem = pushedMemory s 6 :=
  Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s

theorem run_save_and_reserve (s : Cpu) (live : s.ms = none) : execute saveAndReserve s = enteredStack s := by
  let saved := saveSlots.foldl saveRegister s
  have savedLive : saved.ms = none := (entered_live s).trans live
  have savedStack : saved.regs.get .rsp = s.regs.get .rsp - 48#64 := by
    simp only [saved, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same, BitVec.sub_sub]
    rfl
  rw [saveAndReserve, execute_append]
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 24#64), 4⟩
    (X86.run (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) s) = _
  rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live, step_sub_reg_imm _ _ _ savedLive]
  unfold enteredStack
  have regs : saved.regs.get .rsp - 24#64 = stackFloor s := by
    rw [savedStack, stackFloor, BitVec.sub_sub]
    rfl
  change {saved with regs := saved.regs.set .rsp _, flags := _, rip := _} = {saved with
    regs := saved.regs.set .rsp (stackFloor s), flags := _, rip := _}
  simp [Cpu.getReg, Value.writeView, Flags.subResult, Value.trunc_q, regs]
  exact ⟨rfl, rfl⟩

theorem load_pad_step (s : Cpu) (live : s.ms = none) : step loadPad s = padLoaded s := by
  unfold loadPad
  rw [step_mov _ _ _ _ live rfl rfl]
  simp [padLoaded, blocksPadWord, controlOperand, fromReg, Ea.addr, Ea.offset, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView_q,
    BitVec.add_assoc, BitVec.add_comm]

theorem store_pad_step (s : Cpu) (live : s.ms = none) : step padStore s = padStored s := by
  unfold padStore
  rw [step_mov _ _ _ _ live rfl rfl]
  simp [padStored, fromReg, Ea.addr, Ea.offset, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Value.trunc_q, BitVec.add_comm]

theorem entry_moves (s : Cpu) (live : s.ms = none) :
    let out := execute entryMoves s
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 26#64 ∧
    out.regs = (s.regs |>.set .rcx (blocksCountWord s) |>.set .r8 (limb s 0)
      |>.set .r9 (limb s 1) |>.set .r10 (limb s 2) |>.set .r11 (limb s 3)
      |>.set .rbx (limb s 4) |>.set .rbp (limb s 5)) := by
  simp (config := {decide := true}) [entryMoves, execute, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q,
    limb, blocksCountWord, controlOperand, stateOperand, fromReg, Ea.addr, Ea.offset, Cpu.readMem, Regs.get_set_ne, BitVec.add_assoc, BitVec.add_comm]
  bv_kernel

theorem prologue_partition (s : Cpu) (live : s.ms = none) :
    execute blocksEnter s = execute entryMoves (padStored (padLoaded (enteredStack s))) := by
  rw [blocks_enter_partition, execute_append, run_save_and_reserve s live]
  change execute entryMoves (step padStore (step loadPad (enteredStack s))) = _
  rw [load_pad_step _ ((entered_live s).trans live), store_pad_step (padLoaded (enteredStack s)) ((entered_live s).trans live)]

theorem pad_frame (s : Cpu) (p : Word) (away : 72 ≤ (p - stackFloor s).toNat) :
    (padStored (padLoaded (enteredStack s))).mem.read p = s.mem.read p := by
  have padding : 8 ≤ (p - (stackFloor s + 16#64)).toNat :=
    outside_word_of_distance (word := 2) (by decide) (Nat.le_trans (by decide) away)
  have base : savedBase s = stackFloor s + 24#64 := by
    simp only [savedBase, stackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have near : 48 ≤ (p - savedBase s).toNat := by
    rw [base, ← BitVec.sub_sub, BitVec.toNat_sub_of_le (show 24 ≤ (p - stackFloor s).toNat by omega)]
    change 48 ≤ (p - stackFloor s).toNat - 24
    omega
  change ((enteredStack s).mem.writeSize .q (stackFloor s + 16#64) (blocksPadWord (enteredStack s))).read p = _
  rw [Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ padding]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p near

structure EnteredBlocks (before after : Cpu) : Prop where
  pc : after.rip = before.rip + 49#64
  live : after.ms = none
  stack : after.regs.get .rsp = stackFloor before
  state : after.regs.get .rdi = before.regs.get .rdi
  source : after.regs.get .rsi = before.regs.get .rsi
  count : (after.regs.get .rcx).toNat = (blocksCountWord before).toNat
  lowAcc : after.regs.get .r8 = limb before 0
  midAcc : after.regs.get .r9 = limb before 1
  topAcc : after.regs.get .r10 = limb before 2
  lowKey : after.regs.get .r11 = limb before 3
  highKey : after.regs.get .rbx = limb before 4
  scaled : after.regs.get .rbp = limb before 5
  pad : after.mem.readSize .q (stackFloor before + 16#64) = blocksPadWord before
  memory : after.mem = (padStored (padLoaded (enteredStack before))).mem
  outside : ∀ p, 72 ≤ (p - stackFloor before).toNat → after.mem.read p = before.mem.read p

attribute [local irreducible] blocksEnter enteredStack padStored entryMoves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem enter_blocks (s : Cpu) (live : s.ms = none)
    (apart : ∀ i < 48, 72 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - stackFloor s).toNat)
    (ctrl : ∀ i < 16, 72 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - stackFloor s).toNat) :
    EnteredBlocks s (execute blocksEnter s) := by
  rw [prologue_partition _ live]
  let ready := padStored (padLoaded (enteredStack s))
  have readyLive : ready.ms = none := by
    simp only [ready, padStored, padLoaded, entered_live, live]
  have readyPC : ready.rip = s.rip + 23#64 := by
    simp only [ready, padStored, padLoaded, entered_pc, BitVec.add_assoc, BitVec.reduceAdd]
  have readyReg (r : GPR) (other : r ≠ .rsp) (count : r ≠ .rcx) : ready.regs.get r = s.regs.get r := by
    simpa only [ready, padStored, padLoaded, Regs.get_set_ne _ _ _ _ count.symm] using entered_reg s r other
  have originalStack : (enteredStack s).regs.get .rsp = stackFloor s := by
    simp only [enteredStack, Regs.get_set_same]
  have readyStack : ready.regs.get .rsp = stackFloor s := by
    simp only [ready, padStored, padLoaded]
    rw [Regs.get_set_ne _ _ _ _ (by decide), originalStack]
  have stateWord (i : Nat) (hi : i < 6) : limb ready i = limb s i := by
    unfold limb
    rw [readyReg .rdi (by decide) (by decide)]
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pad_frame _ _ (apart (8 * i + j) (by omega))
  obtain ⟨mem, running, pc, regs⟩ := entry_moves ready readyLive
  have controlAddress (r : Nat) (hi : r < 16) : 48 ≤
      (s.regs.get .rdx + BitVec.ofNat 64 r - savedBase s).toNat := by
    have near := ctrl r hi
    have slot : savedBase s = stackFloor s + 24#64 := by
      simp only [savedBase, stackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [slot, ← BitVec.sub_sub]
    rw [BitVec.toNat_sub_of_le (show 24 ≤
      (s.regs.get .rdx + BitVec.ofNat 64 r - stackFloor s).toNat from Nat.le_trans (by decide) near)]
    change 48 ≤ (s.regs.get .rdx + BitVec.ofNat 64 r - stackFloor s).toNat - 24
    omega
  have prePad : blocksPadWord (enteredStack s) = blocksPadWord s := by
    unfold blocksPadWord
    rw [entered_reg _ _ (by decide)]
    apply Mem.readN_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have saved := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s _
      (controlAddress (8 + j) (by change j < 8 at hj; omega))
    rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at saved
    rw [entered_mem]
    exact saved
  have padWord : ready.mem.readSize .q (stackFloor s + 16#64) = blocksPadWord s := by
    simp only [ready, padStored, padLoaded]
    rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, originalStack,
      Crypto.X86_64.read64_write64, prePad]
  have countWord : blocksCountWord ready = blocksCountWord s := by
    unfold blocksCountWord
    rw [readyReg .rdx (by decide) (by decide)]
    apply Mem.readN_congr
    intro j hj
    exact pad_frame _ _ (ctrl j (by change j < 8 at hj; omega))
  refine ⟨?_, running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mem, ?_⟩
  · rw [pc, readyPC, BitVec.add_assoc]
    rfl
  · rw [regs]
    simp (config := {decide := true}) [readyStack, Regs.get_set_ne]
  · rw [regs]
    simp (config := {decide := true}) [readyReg, Regs.get_set_ne]
  · rw [regs]
    simp (config := {decide := true}) [readyReg, Regs.get_set_ne]
  · rw [regs]
    simp [countWord]
  · rw [regs]
    simpa (config := {decide := true}) using stateWord 0 (by decide)
  · rw [regs]
    simpa (config := {decide := true}) using stateWord 1 (by decide)
  · rw [regs]
    simpa (config := {decide := true}) using stateWord 2 (by decide)
  · rw [regs]
    simpa (config := {decide := true}) using stateWord 3 (by decide)
  · rw [regs]
    simpa (config := {decide := true}) using stateWord 4 (by decide)
  · rw [regs]
    simpa (config := {decide := true}) using stateWord 5 (by decide)
  · rw [mem]
    exact padWord
  · intro p away
    rw [mem]
    exact pad_frame _ _ away

end Crypto.Poly1305.X86_64
