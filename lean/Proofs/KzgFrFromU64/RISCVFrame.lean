import Proofs.KzgFrFromU64.RISCVCode
import Proofs.X25519Add.RISCV64Frames
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Kzg.FrFromU64.RISCV64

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

def inputWord (value : Addr) (i : Nat) : Addr := if i = 0 then value else 0

def inputValue (s : CPU) : Addr := s.mem.read64 (s.reg 10#5)

def literal (s : CPU) : CPU :=
  {(((s.put 5#5 (inputValue s)).put 12#5 (s.reg 11#5)).put 10#5 (s.reg 2#5)).put
      11#5 (s.pc + BitVec.ofNat 64 (riscvR2Offset - 28)) with
    pc := s.pc + 24#64
    mem := writeWords s.mem (s.reg 2#5) (inputWord (inputValue s)) 4}

set_option maxRecDepth 12000 in
theorem literal_effect (s : CPU) : execute prepareOperands s = literal s := by
  have zero (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
  have start : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [prepareOperands, loadInput, execute, literal, inputValue, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, inputWord, riscvR2Offset, writeWords, BitVec.add_assoc, zero, start]
  simp only [CPU.advance, CPU.put, CPU.write, Vector.set_set, BitVec.add_assoc] <;> rfl

def entered (s : CPU) := literal (framed s)

theorem entry_effect (s : CPU) : execute beforeCall s = entered s := by
  rw [beforeCall, execute_append, frame_enter, literal_effect]
  rfl

def multiplyBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvFrMulDelta
def continueAt (base : Addr) : Addr := base + 56#64

def called (s : CPU) := call.step (entered s)

theorem call_effect (base : Addr) (s : CPU) (atCall : s.pc = base + 52#64) :
    call.step s = {s.put 1#5 (continueAt base) with pc := multiplyBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvFrMulDelta - riscvCallOffset)} = _
  rw [atCall, continueAt, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.Kzg.FrFromU64.RISCV64
