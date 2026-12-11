import Proofs.KzgFrFromDigest.RISCVRead
import Proofs.X25519Add.RISCV64Frames
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Kzg.FrFromDigest.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

def frameBase (s : CPU) : Addr := s.reg 2#5 - 144#64

def saveStores (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (32 + 8 * i))) 2)

private def writeSlots (s : CPU) (slots : List (Reg × Nat)) : Arm64.Memory :=
  slots.foldl (fun memory (r, i) => memory.write64
    (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) (s.reg r)) s.mem

private theorem store_slots (s : CPU) (slots : List (Reg × Nat)) :
    execute (saveStores slots) s = {s with pc := s.pc + BitVec.ofNat 64 (2 * slots.length), mem := writeSlots s slots} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot remaining ih =>
    obtain ⟨reg, i⟩ := slot
    let memory := s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) (s.reg reg)
    let next := {s with pc := s.pc + 2#64, mem := memory}
    change execute (saveStores remaining) next = _
    rw [ih]
    have time : next.pc + BitVec.ofNat 64 (2 * remaining.length) =
        s.pc + BitVec.ofNat 64 (2 * ((reg, i) :: remaining).length) := by
      change s.pc + 2#64 + BitVec.ofNat 64 (2 * remaining.length) = _
      simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * remaining.length))]
    rw [time]
    rfl

def reserve (s : CPU) : CPU := {(s.put 2#5 (frameBase s)) with pc := s.pc + 2#64}

theorem reserve_stack (s : CPU) : (reserve s).reg 2#5 = frameBase s := by
  simp (config := {decide := true}) [reserve, CPU.reg, CPU.put]

private theorem reserve_other (s : CPU) (r : Reg) (different : r ≠ 2#5) :
    (reserve s).reg r = s.reg r := by
  change (s.put 2#5 (frameBase s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg different]
  split
  · rename_i zero
    subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · rfl

def frameMemory (s : CPU) : Arm64.Memory := writeSlots (reserve s) saved.zipIdx

theorem reserve_effect (s : CPU) : (scalar (.addi 2 2 (-144#64)) 2).step s = reserve s := by
  simp [reserve, frameBase, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance,
    BitVec.sub_eq_add_neg]

theorem prologue_split : prologue = [scalar (.addi 2 2 (-144#64)) 2] ++ saveStores saved.zipIdx := rfl

set_option maxRecDepth 8192 in
theorem frame_enter (s : CPU) :
    execute prologue s = {(s.put 2#5 (frameBase s)) with pc := s.pc + 28#64, mem := frameMemory s} := by
  have step : execute [scalar (.addi 2 2 (-144#64)) 2] s = reserve s := reserve_effect s
  rw [prologue_split, execute_append, step, store_slots]
  simp only [reserve, show saved.zipIdx.length = 13 by decide +kernel, BitVec.add_assoc]
  rfl

def framed (s : CPU) : CPU :=
  {(s.put 2#5 (frameBase s)) with pc := s.pc + 28#64, mem := frameMemory s}

def inputWord (w : Crypto.P256.ModAdd.Words) : Nat → Addr
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def literal (before loads : CPU) : CPU :=
  {(((loads.put 12#5 (before.reg 11#5)).put 10#5 (before.reg 2#5)).put 11#5 (before.pc + BitVec.ofNat 64 (riscvR2Offset - 28))) with
    pc := before.pc + 316#64
    mem := writeWords before.mem (before.reg 2#5) (inputWord (digestWords before.mem (before.reg 10#5))) 4}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem set_operands_effect (before loads : CPU) (effect : InputEffect before loads) :
    execute setOperands loads = literal before loads := by
  have zero (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
  have register (u : CPU) (p : Addr) (m : Arm64.Memory) (r : Reg) :
      ({u with pc := p, mem := m} : CPU).reg r = u.reg r := rfl
  have start : loads.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero loads
  have word12 := congrArg Crypto.P256.ModAdd.Words.low effect.words
  have word13 := congrArg Crypto.P256.ModAdd.Words.midLow effect.words
  have word14 := congrArg Crypto.P256.ModAdd.Words.midHigh effect.words
  have word15 := congrArg Crypto.P256.ModAdd.Words.high effect.words
  simp only [inputValues] at word12 word13 word14 word15
  simp (config := {decide := true}) [setOperands, execute, literal, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, inputWord, riscvR2Offset, writeWords, BitVec.add_assoc, zero, start,
    CPU.advance, CPU.put, CPU.write, Vector.set_set, effect.pc, effect.result, effect.stack, effect.memory,
    register, word12, word13, word14, word15]
  simp (config := {decide := true}) [CPU.reg, BitVec.add_assoc]
  have stack : loads.regs[2] = before.regs[2] := effect.stack
  rw [stack]

def operands (s : CPU) : CPU := literal s (execute inputLoads s)

theorem literal_effect (s : CPU) : execute prepareOperands s = operands s := by
  rw [prepareOperands, execute_append]
  exact set_operands_effect _ _ (input_effect s)

def entered (s : CPU) := operands (framed s)

theorem entry_effect (s : CPU) : execute beforeCall s = entered s := by
  rw [beforeCall, execute_append, frame_enter, literal_effect]
  rfl

def multiplyBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvFrMulDelta
def continueAt (base : Addr) : Addr := base + 348#64

def called (s : CPU) := call.step (entered s)

set_option maxRecDepth 16000 in
theorem call_effect (base : Addr) (s : CPU) (atCall : s.pc = base + 344#64) :
    call.step s = {s.put 1#5 (continueAt base) with pc := multiplyBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvFrMulDelta - riscvCallOffset)} = _
  rw [atCall, continueAt, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

open Crypto.HMACSHA256.ARM64 (writeWords) in
section
private theorem fold_words (m : Arm64.Memory) (base : Addr) (src : Nat → Addr) (n : Nat) :
    (List.range n).foldl (fun mem i => mem.write64 (base + BitVec.ofNat 64 (8 * i)) (src i)) m =
      writeWords m base src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

theorem frame_words (s : CPU) :
    frameMemory s = writeWords s.mem (frameBase s + 32#64) (fun i => (reserve s).reg (saved[i]?.getD 0)) 13 := by
  have indexes : saved.zipIdx = (List.range 13).map (fun i => (saved[i]?.getD 0#5, i)) := by decide +kernel
  simp only [frameMemory]
  change saved.zipIdx.foldl (fun mem (r, i) =>
    mem.write64 ((reserve s).reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) ((reserve s).reg r)) (reserve s).mem = _
  rw [indexes, List.foldl_map]
  have empty : (reserve s).mem = s.mem := rfl
  rw [empty, reserve_stack]
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact fold_words _ _ _ _

end

end Crypto.Kzg.FrFromDigest.RISCV64
