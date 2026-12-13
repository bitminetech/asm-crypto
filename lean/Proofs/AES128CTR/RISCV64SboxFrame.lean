import Proofs.AES128CTR.RISCV64SboxExecution

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (writeWords)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def sboxStack (s : CPU) : BitVec 64 := s.reg 2#5 - 320#64
def sboxSavedBase (s : CPU) : BitVec 64 := sboxStack s + 256#64

private def sboxReserve : Op := scalar (.addi 2 2 (-320#64)) 2
private def sboxSaveWord (i : Fin 8) : Op :=
  scalar (.store .double (inputReg i) 2 (BitVec.ofNat 64 (256 + 8 * i.val))) 2

def sboxFrameSave : List Op :=
  sboxReserve :: (List.finRange 8).map sboxSaveWord

def sboxLoadInputs : List Op :=
  (List.finRange 8).map fun i =>
    scalar (.load .double (inputReg i) 10 (BitVec.ofNat 64 (8 * i.val))) (if i.val < 2 then 2 else 4)

def sboxFrameRestore : List Op :=
  (List.finRange 8).map (fun i => scalar (.load .double (inputReg i) 2 (BitVec.ofNat 64 (256 + 8 * i.val))) 2) ++
    [scalar (.addi 2 2 320#64) 2, scalar (.addi 10 0 0) 2, scalar .ret 2]

set_option maxRecDepth 8192 in
theorem sbox_frame_bound :
    (sboxInstructions.take 9).mapM decodeChunk = some sboxFrameSave ∧
    ((sboxInstructions.drop 9).take 8).mapM decodeChunk = some sboxLoadInputs ∧
    (sboxInstructions.drop 420).mapM decodeChunk = some sboxFrameRestore := by
  decide +kernel

def sboxSavedMemory (s : CPU) : Crypto.RISCV64.Memory :=
  writeWords s.mem (sboxSavedBase s) (fun i => s.reg (inputReg (Fin.ofNat 8 i))) 8

private theorem input_lanes : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel

private theorem sbox_save_word (s : CPU) (i : Fin 8) :
    (sboxSaveWord i).step s = (s.advance 2).write
      (s.mem.write64 (s.reg 2#5 + 256#64 + BitVec.ofNat 64 (8 * i.val)) (s.reg (inputReg i))) := by
  simp only [sboxSaveWord, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem sbox_save_words (s : CPU) (indices : List (Fin 8)) :
    let out := runDecoded (indices.map sboxSaveWord) s
    out.mem = writeLanes s.mem (s.reg 2#5 + 256#64) (squareInputs s) indices ∧
    out.regs = s.regs ∧ out.pc = s.pc + BitVec.ofNat 64 (2 * indices.length) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := (sboxSaveWord i).step s
    obtain ⟨mem, regs, pc⟩ := ih next
    have op := sbox_save_word s i
    have same (r : Crypto.RISCV64.Reg) : next.reg r = s.reg r := by dsimp only [next]; rw [op]; rfl
    have kept : next.regs = s.regs := by dsimp only [next]; rw [op]; rfl
    simp only [List.map_cons, List.length_cons, runDecoded, List.foldl_cons]
    refine ⟨?_, regs.trans kept, ?_⟩
    · change (runDecoded (tail.map sboxSaveWord) next).mem = _
      rw [mem, same, show squareInputs next = squareInputs s by exact funext (fun j => same (inputReg j))]
      rw [show next.mem = _ from congrArg CPU.mem op]
      rfl
    · change (runDecoded (tail.map sboxSaveWord) next).pc = _
      rw [pc, show next.pc = s.pc + 2#64 from congrArg CPU.pc op,
        Nat.mul_succ, Nat.add_comm (2 * tail.length), BitVec.ofNat_add, BitVec.add_assoc]

private theorem sbox_reserve_effect (s : CPU) :
    sboxReserve.step s = (s.advance 2).put 2#5 (s.reg 2#5 + (-320#64)) := rfl

set_option maxRecDepth 8192 in
theorem sbox_save_effect (s : CPU) :
    let out := runDecoded sboxFrameSave s
    out.mem = sboxSavedMemory s ∧ out.pc = s.pc + 18#64 ∧ out.reg 2#5 = sboxStack s ∧
    out.reg 1#5 = s.reg 1#5 ∧ out.reg 10#5 = s.reg 10#5 := by
  let reserved := sboxReserve.step s
  obtain ⟨memory, regs, pc⟩ := sbox_save_words reserved (List.finRange 8)
  have sp : reserved.reg 2#5 = sboxStack s := by
    dsimp only [reserved]
    rw [sbox_reserve_effect, Crypto.RISCV64.reg_put, sboxStack, BitVec.sub_eq_add_neg]
    rfl
  have same (r : Crypto.RISCV64.Reg) (ne : r ≠ 2#5) : reserved.reg r = s.reg r := by
    dsimp only [reserved]
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [sbox_reserve_effect, Crypto.RISCV64.reg_put, ne, zero]
  have inputs : squareInputs reserved = squareInputs s := by
    funext i
    exact same _ (by fin_cases i <;> decide)
  have frame (r : Crypto.RISCV64.Reg) :
      (runDecoded ((List.finRange 8).map sboxSaveWord) reserved).reg r = reserved.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
  simp only [sboxFrameSave, runDecoded, List.foldl_cons]
  refine ⟨?_, ?_, (frame _).trans sp, (frame _).trans (same _ (by decide)), (frame _).trans (same _ (by decide))⟩
  · change (runDecoded ((List.finRange 8).map sboxSaveWord) reserved).mem = _
    rw [memory, inputs, sp, write_lanes_agree]
    rfl
  · change (runDecoded ((List.finRange 8).map sboxSaveWord) reserved).pc = _
    rw [pc, show reserved.pc = s.pc + 2#64 from rfl, List.length_finRange, BitVec.add_assoc]
    rfl

set_option maxRecDepth 4096 in
theorem sbox_inputs_effect (s : CPU) :
    let out := runDecoded sboxLoadInputs s
    squareInputs out = sourcePlanes s ∧ out.mem = s.mem ∧ out.pc = s.pc + 28#64 ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 10#5 = s.reg 10#5 := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [sboxLoadInputs, input_lanes, squareInputs, sourcePlanes, laneAddress, inputReg,
        runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Width.load]
  · simp (config := {decide := true}) [sboxLoadInputs, input_lanes, inputReg,
      runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem sbox_restore_effect (s : CPU) :
    let out := runDecoded sboxFrameRestore s
    out.mem = s.mem ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧
    out.reg 2#5 = s.reg 2#5 + 320#64 ∧ out.reg 10#5 = 0#64 ∧
    ∀ i : Fin 8, out.reg (inputReg i) = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (256 + 8 * i.val)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try (intro i; fin_cases i)
  all_goals simp (config := {decide := true}) [sboxFrameRestore, input_lanes, inputReg,
    runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]

end Crypto.AES128CTR.RISCV64
