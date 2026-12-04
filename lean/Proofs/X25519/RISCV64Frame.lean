import Proofs.X25519.RISCV64SailStep
import Proofs.HMACSHA256.ARM64Memory
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_advance reg_put)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

def savedRegs : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def saveSlot (entry : Reg × Nat) : Op :=
  scalar (.store .double entry.1 2 (BitVec.ofNat 64 (512 + 8 * entry.2))) 4

def restoreSlot (entry : Reg × Nat) : Op :=
  scalar (.load .double entry.1 2 (BitVec.ofNat 64 (512 + 8 * entry.2))) 4

def prologue : List Op := scalar (.addi 2 2 (-624#64)) 4 :: savedRegs.zipIdx.map saveSlot

def epilogue : List Op := savedRegs.zipIdx.map restoreSlot ++ [scalar (.addi 2 2 624) 4, scalar .ret 2]

set_option maxRecDepth 16384 in
theorem frame_bytes :
    (instructions.take 14).mapM decodeChunk = some prologue ∧
      (instructions.drop (instructions.length - 15)).mapM decodeChunk = some epilogue := by decide +kernel

private abbrev runFrame (ops : List Op) (s : CPU) := ops.foldl (fun s op => op.step s) s

def pushed (s : CPU) : Arm64.Memory :=
  writeWords s.mem (s.reg 2 - 624#64 + 512#64) (fun j => s.reg savedRegs[j]!) 13

structure FrameEntry (s out : CPU) : Prop where
  stack : out.reg 2 = s.reg 2 - 624#64
  regs : ∀ r, r ≠ 2 → out.reg r = s.reg r
  memory : out.mem = pushed s
  pc : out.pc = s.pc + 56#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem save_frame (s : CPU) : FrameEntry s (runFrame prologue s) := by
  constructor
  all_goals
    simp (config := {decide := true}) [prologue, runFrame, savedRegs, saveSlot, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.store, CPU.write, CPU.advance, CPU.put, CPU.reg, pushed, writeWords,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  intro r h
  have hn : r.toNat ≠ 2 := fun same => h (BitVec.eq_of_toNat_eq same)
  by_cases zero : r = 0#5 <;> simp [Vector.getElem_set, hn, Ne.symm hn, zero]

end Crypto.X25519.Ladder.RISCV64
