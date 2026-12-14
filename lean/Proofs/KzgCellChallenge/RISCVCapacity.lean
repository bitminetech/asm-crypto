import Proofs.KzgCellChallenge.Capacity
import Proofs.KzgCellChallenge.RISCVMetadata

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified

open Crypto.Kzg.CellChallenge.Profiles
open Crypto.Poly1305.RISCV64 (Op decodeChunk)

def delivery : Image → Linked
  | .linuxProbe => linux_riscv64_probe
  | .linuxRunner => linux_riscv64_runner

def checkOps : List Op := [
  scalar ⟨.load .double 5 10 0, 4⟩, scalar ⟨.load .double 6 10 16, 4⟩,
  scalar ⟨.addi 7 0 48, 4⟩, .mul false 5 5 7,
  scalar ⟨.addi 7 0 4096, 2⟩, scalar ⟨.addi 7 7 (-1984#64), 4⟩,
  .mul false 6 6 7, scalar ⟨.add 5 5 6, 2⟩, scalar ⟨.addi 5 5 112, 4⟩,
  scalar ⟨.load .double 6 11 0, 4⟩, scalar ⟨.add 7 0 10, 2⟩, scalar ⟨.add 10 0 12, 2⟩,
  scalar ⟨.addi 12 11 8, 4⟩, scalar ⟨.add 11 0 7, 2⟩, scalar ⟨.branch .geu 6 5 18, 4⟩]

def shortOps : List Op := [scalar ⟨.addi 10 0 1, 2⟩, scalar ⟨.ret, 2⟩]

def guardChunks (l : Linked) : List (Array UInt8) :=
  [0, 4, 8, 12, 16, 18, 22, 26, 28, 32, 36, 38, 40, 44, 46, 50, 52, 54].zipWith
    (fun lo hi => l.instructions.extract lo hi) [4, 8, 12, 16, 18, 22, 26, 28, 32, 36, 38, 40, 44, 46, 50, 52, 54]

theorem guard_exact (p : Image) :
    (guardChunks (delivery p)).mapM decodeChunk = some (checkOps ++ shortOps) := by
  cases p <;> decide +kernel

open Crypto.RISCV64 (CPU Addr Instruction Width)
open Crypto.Poly1305.RISCV64 (execute)

def required (s : CPU) := scratchWord (s.mem.read64 (s.reg 10#5)) (s.mem.read64 (s.reg 10#5 + 16#64))

structure Ready (s t : CPU) : Prop where
  pc : t.pc = (if (required s).toNat ≤ (s.mem.read64 (s.reg 11#5)).toNat
               then s.pc + 64#64 else s.pc + 50#64)
  result : t.reg 10#5 = s.reg 12#5
  request : t.reg 11#5 = s.reg 10#5
  work : t.reg 12#5 = s.reg 11#5 + 8#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

private theorem mul48 (r : Addr) : BitVec.ofNat 64 (r.toNat * 48) = r * 48#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat]
  simp

private theorem mul2112 (r : Addr) : BitVec.ofNat 64 (r.toNat * 2112) = r * 2112#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat]
  simp

def counted (s : CPU) : CPU :=
  { ((s.put 5#5 (required s)).put 6#5 (s.mem.read64 (s.reg 11#5))).put 7#5 2112#64
    with pc := s.pc + 36#64 }

theorem count_effect (s : CPU) : execute (checkOps.take 10) s = counted s := by
  simp (config := {decide := true}) [checkOps, execute, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, Crypto.RISCV64.reg_zero]
  simp only [CPU.advance, CPU.put, CPU.reg, Vector.getElem_set, Vector.set_set, counted, required,
    scratchWord, BitVec.add_assoc]
  simp (config := {decide := true}) [Vector.getElem_set, mul48, mul2112, BitVec.add_assoc]
  apply Vector.ext
  intro i hi
  by_cases five : i = 5 <;> by_cases six : i = 6 <;> by_cases seven : i = 7 <;>
    simp (config := {decide := true}) [Vector.getElem_set, eq_comm, five, six, seven]

theorem guard_effect (s : CPU) : Ready s (execute checkOps s) := by
  have part : execute checkOps s = execute (checkOps.drop 10) (counted s) := by
    rw [← count_effect, ← Crypto.Poly1305.RISCV64.execute_append, List.take_append_drop]
  rw [part]
  constructor <;>
    simp (config := {decide := true}) [checkOps, execute, counted, scalar, liftInstruction, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Branch.taken, BitVec.ult_eq_decide,
      CPU.advance, CPU.put, CPU.reg, Vector.getElem_set, BitVec.add_assoc]
  all_goals split <;> simp_all

end Crypto.Kzg.CellChallenge.RISCV64.Qualified
