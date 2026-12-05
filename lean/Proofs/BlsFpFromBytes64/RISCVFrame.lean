import Proofs.BlsFpFromBytes64.RISCVCode

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.X25519.Add.RISCV64 (scalar)

def saveStores (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (144 + 8 * i))) 2)

def spill (s : CPU) (slots : List (Reg × Nat)) : Arm64.Memory :=
  slots.foldl (fun m (r, i) => m.write64 (s.reg 2 + BitVec.ofNat 64 (144 + 8 * i)) (s.reg r)) s.mem

def reserve (s : CPU) : CPU := {(s.put 2 (s.reg 2 - 256#64)) with pc := s.pc + 2#64}

def captureArgs : List Op := [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]

def framed (s : CPU) : CPU :=
  {reserve s with pc := s.pc + 28#64, mem := spill (reserve s) saved.zipIdx}

def captured (s : CPU) : CPU :=
  {((framed s).put 9 (s.reg 10)).put 18 (s.reg 11) with pc := s.pc + 32#64}

theorem spill_effect (s : CPU) (slots : List (Reg × Nat)) :
    execute (saveStores slots) s = {s with pc := s.pc + BitVec.ofNat 64 (2 * slots.length), mem := spill s slots} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot remaining ih =>
    obtain ⟨reg, i⟩ := slot
    let memory := s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (144 + 8 * i)) (s.reg reg)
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

theorem reserve_effect (s : CPU) : (scalar (.addi 2 2 (-256#64)) 2).step s = reserve s := by
  simp [reserve, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance,
    BitVec.sub_eq_add_neg]

theorem frame_keeps_register (s : CPU) (r : Reg) (other : r ≠ 2) :
    (framed s).reg r = s.reg r := by
  change (s.put 2 (s.reg 2 - 256#64)).reg r = _
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem move_step (s : CPU) (dst src : Reg) :
    (scalar (.add dst 0 src) 2).step s = (s.advance 2).put dst (s.reg src) := by
  simp [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_zero]
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  rw [zero, BitVec.zero_add]

theorem capture_effect (s : CPU) : execute capture s = captured s := by
  have shape : capture = ([scalar (.addi 2 2 (-256#64)) 2] ++ saveStores saved.zipIdx) ++ captureArgs := rfl
  have one : execute [scalar (.addi 2 2 (-256#64)) 2] s = reserve s := reserve_effect s
  rw [shape, execute_append, execute_append, one, spill_effect]
  let updated : CPU := { reserve s with
    pc := (reserve s).pc + BitVec.ofNat 64 (2 * saved.zipIdx.length)
    mem := spill (reserve s) saved.zipIdx }
  change execute captureArgs updated = captured s
  have done : updated = framed s := by
    simp only [updated, reserve, framed, show saved.zipIdx.length = 13 by decide +kernel, BitVec.add_assoc]
    rfl
  rw [done]
  change (scalar (.add 18 0 11) 2).step ((scalar (.add 9 0 10) 2).step (framed s)) = _
  simp only [move_step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    if_neg (by decide : (11 : Reg) ≠ 9), if_neg (by decide : (11 : Reg) ≠ 0),
    frame_keeps_register _ 10 (by decide), frame_keeps_register _ 11 (by decide)]
  simp [captured, framed, CPU.advance, CPU.put, BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.BlsFpFromBytes64.RISCV64
