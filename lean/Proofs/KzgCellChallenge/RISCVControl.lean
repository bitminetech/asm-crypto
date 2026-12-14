import Proofs.KzgCellChallenge.RISCVPrefix

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Width CPU.advance CPU.put CPU.write)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment)

inductive Loop | commitments | records

def Loop.head : Loop → Nat
  | .commitments => 260
  | .records => 304

def Loop.stop : Loop → Nat
  | .commitments => 302
  | .records => 530

def Loop.limit : Loop → Reg
  | .commitments => 20
  | .records => 21

def Loop.guard (loop : Loop) : List Op :=
  [scalar ⟨.branch .geu 23 loop.limit (BitVec.ofNat 64 (loop.stop - loop.head)), 4⟩]

def Loop.tailSite : Loop → Nat
  | .commitments => 298
  | .records => 526

def Loop.back (loop : Loop) : List Op :=
  [scalar ⟨.addi 23 23 1, 2⟩,
   scalar ⟨.jump (BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int) - 2)), 2⟩]

def reset : List Op := [scalar ⟨.addi 23 0 0, 2⟩]

theorem exact_control (image : Image) (loop : Loop) :
    checkFragment image.chunks loop.head loop.guard = true ∧
      checkFragment image.chunks loop.tailSite loop.back = true := by
  cases image <;> cases loop <;> decide +kernel

theorem exact_reset (image : Image) : checkFragment image.chunks 302 reset = true := by
  cases image <;> decide +kernel

theorem guard_effect (s : CPU) (loop : Loop) :
    execute loop.guard s = {s with pc :=
      if (s.reg loop.limit).toNat ≤ (s.reg 23#5).toNat then s.pc + BitVec.ofNat 64 (loop.stop - loop.head)
      else s.pc + 4#64} := by
  cases loop <;>
    simp [Loop.guard, Loop.limit, Loop.head, Loop.stop, scalar, liftInstruction, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.Branch.taken, BitVec.ult_eq_decide, CPU.advance]
  all_goals split <;> simp_all

theorem back_effect (s : CPU) (loop : Loop) :
    execute loop.back s = {(s.put 23#5 (s.reg 23#5 + 1#64)) with
      pc := s.pc + BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int))} := by
  cases loop <;>
    simp [Loop.back, Loop.head, Loop.tailSite, scalar, liftInstruction, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.put, CPU.advance, BitVec.add_assoc]

theorem reset_effect (s : CPU) : execute reset s = (s.advance 2).put 23#5 0#64 := by
  simp [reset, scalar, liftInstruction, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

def commitmentArgs : List Op := [
  scalar ⟨.load .double 6 18 8, 4⟩, scalar ⟨.slli 7 23 3, 4⟩, scalar ⟨.add 6 6 7, 2⟩,
  scalar ⟨.load .double 14 6 0, 4⟩, scalar ⟨.addi 15 0 48, 4⟩]

def indexArgs (cell : Bool) : List Op :=
  (if cell then [] else [scalar ⟨.slli 7 23 3, 4⟩]) ++
  [scalar ⟨.load .double 6 18 (if cell then 32 else 24), 4⟩,
   scalar ⟨.add 6 6 7, 2⟩, scalar ⟨.load .double 14 6 0, 4⟩]

def cellArgs : List Op := [
  scalar ⟨.addi 22 22 16, 2⟩, scalar ⟨.load .double 14 18 40, 4⟩,
  scalar ⟨.slli 6 23 11, 4⟩, scalar ⟨.add 14 14 6, 2⟩, scalar ⟨.addi 15 0 1, 2⟩, scalar ⟨.slli 15 15 11, 2⟩]

def proofArgs : List Op := [
  scalar ⟨.load .double 14 18 48, 4⟩, scalar ⟨.addi 5 0 48, 4⟩,
  .mul false 6 23 5, scalar ⟨.add 14 14 6, 2⟩, scalar ⟨.addi 15 0 48, 4⟩]

def callArgs (hash : Bool) : List Op :=
  [scalar ⟨.add (if hash then 10 else 11) 0 (if hash then 19 else 9), 2⟩, scalar ⟨.add (if hash then 11 else 10) 0 22, 2⟩]

theorem exact_arguments (image : Image) :
    checkFragment image.chunks 264 commitmentArgs = true ∧
    checkFragment image.chunks 308 (indexArgs false) = true ∧
    checkFragment image.chunks 386 (indexArgs true) = true ∧
    checkFragment image.chunks 460 cellArgs = true ∧
    checkFragment image.chunks 492 proofArgs = true ∧
    checkFragment image.chunks 530 (callArgs true) = true ∧
    checkFragment image.chunks 538 (callArgs false) = true := by
  cases image <;> decide +kernel

def requestAddress (s : CPU) (off : Addr) : Addr :=
  s.mem.read64 (s.reg 18#5 + off)

def selectedAddress (s : CPU) (off : Addr) : Addr :=
  requestAddress s off + (s.reg 23#5 <<< 3)

theorem commit_arguments (s : CPU) :
    let out := execute commitmentArgs s
    out.pc = s.pc + 18#64 ∧ out.reg 14#5 = s.mem.read64 (selectedAddress s 8#64) ∧
      out.reg 15#5 = 48#64 ∧ out.reg 22#5 = s.reg 22#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [commitmentArgs, selectedAddress, requestAddress, scalar, liftInstruction, execute,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load]
  all_goals simp [CPU.advance, CPU.put, CPU.write, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

def copiedCommitArgs (s : CPU) : CPU :=
  let scaled := s.reg 23#5 <<< 3
  let slot := selectedAddress s 8#64
  ((((s.advance 18).put 7#5 scaled).put 6#5 slot).put 14#5 (s.mem.read64 slot)).put 15#5 48#64

theorem commitment_setup (s : CPU) : execute commitmentArgs s = copiedCommitArgs s := by
  simp (config := {decide := true}) [commitmentArgs, copiedCommitArgs, selectedAddress, requestAddress, scalar,
    liftInstruction, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load]
  simp [CPU.advance, CPU.put, CPU.write, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  congr 1
  apply Vector.ext
  intro j fits
  by_cases six : j = 6 <;> by_cases seven : j = 7 <;>
    simp (config := {decide := true}) [Vector.getElem_set, eq_comm, six, seven]

theorem commit_setup_register (s : CPU) (r : Reg)
    (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h14 : r ≠ 14#5) (h15 : r ≠ 15#5) :
    (execute commitmentArgs s).reg r = s.reg r := by
  rw [commitment_setup]
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero (copiedCommitArgs s)).trans (Crypto.RISCV64.reg_zero s).symm
  · simp [copiedCommitArgs, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, zero, h6, h7, h14, h15]

end Crypto.Kzg.CellChallenge.RISCV64
