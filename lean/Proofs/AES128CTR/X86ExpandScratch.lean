import Proofs.AES128CTR.X86ExpandTransform

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read byteView_read32 byteView_write32 byteView_read64)
open Crypto.ARM64.Imported (read32_write32 read8_write32_outside)

def subWordBuffer (s : Cpu) : Val := s.regs.get .rsp + 176#64

private def subWordLaneOffset (i : Fin 8) : Val := BitVec.ofNat 64 (176 + 8 * i.val)

def clearSubWordLane (i : Fin 8) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := subWordLaneOffset i}) (.imm 0#64), 12⟩

def clearSubWordCode : List Instr := (List.finRange 8).map clearSubWordLane

def storeSubWord : Instr := ⟨.mov .d (.mem {base := some .rsp, disp := 176#64}) (.reg .r14), 8⟩

theorem expand_scratch_code_bound :
    ((expandInstructions.drop 19).take 9).mapM decodeChunk = some (clearSubWordCode ++ [storeSubWord]) := by
  decide +kernel

theorem trunc_d_setWidth (word : Val) : Value.trunc .d word = (word.setWidth 32).setWidth 64 := by
  simp [Value.trunc, Size.mask]
  bv_kernel

theorem clear_subword_step (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    step (clearSubWordLane i) s = {s with
      mem := s.mem.writeSize .q (laneAddress (subWordBuffer s) i) 0#64
      rip := s.rip + 12#64} := by
  simp [clearSubWordLane, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Value.trunc_q, Cpu.setRip, laneAddress, subWordBuffer,
    subWordLaneOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (s.regs.get .rsp)]

private theorem clear_subword_fold (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none) :
    let out := execute (indices.map clearSubWordLane) s
    out.mem = writeLanes s.mem (subWordBuffer s) (fun _ => 0#64) indices ∧
    out.regs = s.regs ∧ out.ms = none ∧ out.rip = s.rip + BitVec.ofNat 64 (12 * indices.length) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, live, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := step (clearSubWordLane i) s
    have stepEffect : next = _ := clear_subword_step s i live
    have still : next.ms = none := (congrArg Cpu.ms stepEffect).trans live
    obtain ⟨memory, regs, active, pc⟩ := ih next still
    have pointer : subWordBuffer next = subWordBuffer s := by rw [stepEffect]; rfl
    change (execute (tail.map clearSubWordLane) next).mem = _ ∧
      (execute (tail.map clearSubWordLane) next).regs = _ ∧
      (execute (tail.map clearSubWordLane) next).ms = none ∧
      (execute (tail.map clearSubWordLane) next).rip = _
    have preserved : next.regs = s.regs := by rw [stepEffect]
    refine ⟨?_, regs.trans preserved, active, ?_⟩
    · rw [memory, pointer, show next.mem = _ from congrArg Cpu.mem stepEffect]
      rfl
    · rw [pc, show next.rip = _ from congrArg Cpu.rip stepEffect,
        List.length_cons, Nat.mul_succ, Nat.add_comm (12 * tail.length), BitVec.ofNat_add, BitVec.add_assoc]

private theorem store_subword_effect (s : Cpu) (live : s.ms = none) :
    step storeSubWord s = {s with
      mem := s.mem.writeSize .d (subWordBuffer s) ((s.regs.get .r14).setWidth 32 |>.setWidth 64)
      rip := s.rip + 8#64} := by
  rw [storeSubWord, step_mov_mem_reg _ _ _ live rfl]
  simp [Cpu.getReg, subWordBuffer, Ea.addr, Ea.offset, trunc_d_setWidth, BitVec.add_comm]

theorem low_half_read64 (m : Arm64.Memory) (p : Val) : (m.read64 p).setWidth 32 = m.read32 p := by
  have pair : m.read64 p = m.read32 (p + 4#64) ++ m.read32 p := by
    simp only [Arm64.Memory.read64, Arm64.Memory.read32, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    generalize m.read8 (p + 7#64) = a, m.read8 (p + 6#64) = b, m.read8 (p + 5#64) = c, m.read8 (p + 4#64) = d
    generalize m.read8 (p + 3#64) = e, m.read8 (p + 2#64) = f, m.read8 (p + 1#64) = g, m.read8 p = h
    calc
      a ++ b ++ c ++ d ++ e ++ f ++ g ++ h = (a ++ b ++ c ++ d ++ e ++ f) ++ (g ++ h) := BitVec.append_assoc
      _ = (a ++ b ++ c ++ d ++ e) ++ (f ++ (g ++ h)) := BitVec.append_assoc
      _ = (a ++ b ++ c ++ d) ++ (e ++ (f ++ (g ++ h))) := BitVec.append_assoc
      _ = (a ++ b ++ c ++ d) ++ (e ++ f ++ (g ++ h)) := congrArg ((a ++ b ++ c ++ d) ++ ·) BitVec.append_assoc'
      _ = _ := congrArg ((a ++ b ++ c ++ d) ++ ·) BitVec.append_assoc'
  rw [pair, BitVec.setWidth_append_eq_right]

def rotateSubWordEntry (s : Cpu) : Cpu := step storeSubWord (execute clearSubWordCode (step expandRotate s))

set_option maxRecDepth 8192 in
theorem rotate_subword_entry_effect (s : Cpu) (live : s.ms = none) :
    let out := rotateSubWordEntry s
    ((out.mem.readSize .q (subWordBuffer s)).setWidth 32) = ((s.regs.get .r14).setWidth 32).rotateRight 8 ∧
    (∀ r, r ≠ .r14 → out.regs.get r = s.regs.get r) ∧
    out.ms = none ∧ out.rip = s.rip + 108#64 ∧
    (∀ p, 64 ≤ (p - subWordBuffer s).toNat → out.mem.read p = s.mem.read p) := by
  let rotated := step expandRotate s
  let cleared := execute clearSubWordCode rotated
  obtain ⟨registers, mem, active, pc⟩ := expand_rotate_effect s live
  obtain ⟨clearMem, clearRegs, clearLive, clearPC⟩ := clear_subword_fold rotated (List.finRange 8) active
  have pointer : subWordBuffer rotated = subWordBuffer s := by
    unfold subWordBuffer
    rw [registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.r14 ≠ GPR.rsp)]
  have outputPtr : subWordBuffer cleared = subWordBuffer s := by
    unfold subWordBuffer
    rw [show cleared.regs = _ from clearRegs]
    exact pointer
  have stored : rotateSubWordEntry s = _ := store_subword_effect cleared clearLive
  have word : (cleared.regs.get .r14).setWidth 32 = ((s.regs.get .r14).setWidth 32).rotateRight 8 := by
    rw [show cleared.regs = _ from clearRegs, registers, Regs.get_set_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  dsimp only
  rw [stored]
  refine ⟨?_, ?_, clearLive, ?_, ?_⟩
  · rw [byteView_read64, outputPtr, byteView_write32, low_half_read64, read32_write32]
    exact word
  · intro r keep
    change cleared.regs.get r = _
    rw [show cleared.regs = _ from clearRegs, registers, Regs.get_set_ne _ _ _ _ keep.symm]
  · change cleared.rip + 8#64 = _
    rw [show cleared.rip = _ from clearPC, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro p outside
    have formula : cleared.mem = writeLanes s.mem (subWordBuffer s) (fun _ => 0#64) (List.finRange 8) := by
      rw [show cleared.mem = _ from clearMem, pointer, mem]
    change (cleared.mem.writeSize .d (subWordBuffer cleared) _).read p = _
    rw [← byteView_read, outputPtr, byteView_write32, read8_write32_outside _ _ _ _ (Nat.le_trans (by decide) outside),
      byteView_read, formula]
    exact lane_stores_outside _ _ _ _ _ outside

end Crypto.AES128CTR.X86_64
