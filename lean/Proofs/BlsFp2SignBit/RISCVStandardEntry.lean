import Proofs.BlsFp2SignBit.RISCVStandardCode
import Proofs.BlsFpCanonical.RISCVMemory

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64 (saved)

def frameBase (s : CPU) : Addr := s.reg 2#5 - 128#64

def stores (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (16 + 8 * i))) 2)

def writtenFrame (s : CPU) (slots : List (Reg × Nat)) : Arm64.Memory :=
  slots.foldl (fun memory (r, i) => memory.write64
    (s.reg 2#5 + BitVec.ofNat 64 (16 + 8 * i)) (s.reg r)) s.mem

private theorem store_frame (s : CPU) (slots : List (Reg × Nat)) :
    execute (stores slots) s = {s with pc := s.pc + BitVec.ofNat 64 (2 * slots.length), mem := writtenFrame s slots} := by
  induction slots generalizing s with
  | nil => simp [stores, execute, writtenFrame]
  | cons slot rest ih =>
    obtain ⟨r, i⟩ := slot
    let updated := {s with pc := s.pc + 2#64, mem := s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (16 + 8 * i)) (s.reg r)}
    change execute (stores rest) updated = _
    rw [ih]
    have clock : updated.pc + BitVec.ofNat 64 (2 * rest.length) =
        s.pc + BitVec.ofNat 64 (2 * ((r,i) :: rest).length) := by
      simp only [updated, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * rest.length))]
    rw [clock]
    rfl

def reserved (s : CPU) := {(s.put 2#5 (frameBase s)) with pc := s.pc + 2#64}

def framed (s : CPU) : CPU :=
  { (s.put 2#5 (frameBase s)) with
    pc := s.pc + 28#64
    mem := writtenFrame (reserved s) saved.zipIdx }

private theorem reserves (s : CPU) : execute [scalar (.addi 2 2 (-128#64)) 2] s = reserved s := by
  simp [reserved, frameBase, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance, BitVec.sub_eq_add_neg]

theorem frame_effect (s : CPU) : execute frame s = framed s := by
  have split : frame = [scalar (.addi 2 2 (-128#64)) 2] ++ stores saved.zipIdx := rfl
  rw [split, execute_append, reserves, store_frame]
  simp only [framed, reserved, show saved.zipIdx.length = 13 by decide +kernel, BitVec.add_assoc]
  rfl

def firstArgs : List Op := [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2,
  scalar (.add 10 0 18) 2, scalar (.add 11 0 2) 2]

def firstState (s : CPU) : CPU :=
  {(((s.put 9#5 (s.reg 11#5)).put 18#5 (s.reg 10#5)).put 10#5 (s.reg 10#5)).put 11#5 (s.reg 2#5)
    with pc := s.pc + 8#64}

private theorem first_args (s : CPU) : execute firstArgs s = firstState s := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [firstArgs, firstState, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, Crypto.RISCV64.reg_put, BitVec.add_assoc, zero]

theorem first_ready (s : CPU) : execute beforeFirst s = firstState (framed s) := by
  rw [show beforeFirst = frame ++ firstArgs from rfl, execute_append, frame_effect, first_args]

def secondState (s : CPU) : CPU :=
  {(s.put 10#5 (s.reg 18#5 + 48#64)).put 11#5 (s.reg 2#5 + 8#64) with pc := s.pc + 6#64}

theorem second_ready (s : CPU) : execute beforeSecond s = secondState s := by
  simp (config := {decide := true}) [beforeSecond, secondState, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, Crypto.RISCV64.reg_put, BitVec.add_assoc]

def signBase (base : Addr) := base + BitVec.ofInt 64 riscvSignDelta

theorem first_edge (base : Addr) (s : CPU) (pc : s.pc = base + 36#64) :
    firstCall.step s = {s.put 1#5 (base + 40#64) with pc := signBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvSignDelta - 36)} = _
  rw [pc, signBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem second_edge (base : Addr) (s : CPU) (pc : s.pc = base + 46#64) :
    secondCall.step s = {s.put 1#5 (base + 50#64) with pc := signBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvSignDelta - 46)} = _
  rw [pc, signBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
