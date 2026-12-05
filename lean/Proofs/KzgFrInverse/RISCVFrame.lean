import Proofs.KzgFrInverse.RISCVEntry

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def allocation (locals : Nat) : Nat := 112 + locals

def stackBase (locals : Nat) (s : CPU) : Addr :=
  s.reg 2#5 - BitVec.ofNat 64 (allocation locals)

def reserveStack (locals : Nat) : Op :=
  scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (allocation locals))) 2

def saveRegisters (locals : Nat) (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (locals + 8 * i))) 2)

def frame (locals : Nat) : List Op := reserveStack locals :: saveRegisters locals saved.zipIdx

def savedMemory (locals : Nat) (s : CPU) (slots : List (Reg × Nat)) : Arm64.Memory :=
  slots.foldl (fun memory (r, i) => memory.write64
    (s.reg 2#5 + BitVec.ofNat 64 (locals + 8 * i)) (s.reg r)) s.mem

private theorem save_registers_effect (locals : Nat) (slots : List (Reg × Nat)) (s : CPU) :
    run (saveRegisters locals slots) s =
      {s with pc := s.pc + BitVec.ofNat 64 (2 * slots.length), mem := savedMemory locals s slots} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot remaining ih =>
    obtain ⟨reg, i⟩ := slot
    let memory := s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (locals + 8 * i)) (s.reg reg)
    let next := {s with pc := s.pc + 2#64, mem := memory}
    change run (saveRegisters locals remaining) next = _
    rw [ih]
    have time : next.pc + BitVec.ofNat 64 (2 * remaining.length) =
        s.pc + BitVec.ofNat 64 (2 * ((reg, i) :: remaining).length) := by
      change s.pc + 2#64 + BitVec.ofNat 64 (2 * remaining.length) = _
      simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * remaining.length))]
    rw [time]
    rfl

theorem reserved_effect (locals : Nat) (s : CPU) :
    (reserveStack locals).step s = {(s.put 2#5 (stackBase locals s)) with pc := s.pc + 2#64} := by
  simp [reserveStack, stackBase, scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg, CPU.advance, CPU.put]

def framed (locals : Nat) (s : CPU) : CPU :=
  let lowered := s.put 2#5 (stackBase locals s)
  {lowered with pc := s.pc + 28#64, mem := savedMemory locals lowered saved.zipIdx}

theorem frame_effect (locals : Nat) (s : CPU) : run (frame locals) s = framed locals s := by
  change run (saveRegisters locals saved.zipIdx) ((reserveStack locals).step s) = _
  rw [reserved_effect, save_registers_effect]
  simp only [framed, show saved.zipIdx.length = 13 by decide +kernel, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem frame_decode :
    (List.range 14).map (fun i => inverseAt (2 * i)) = (frame 0).map some ∧
      (List.range 14).map (fun i => powerAt (2 * i)) = (frame 64).map some := by
  decide +kernel

end Crypto.Kzg.FrInverse.RISCV64
