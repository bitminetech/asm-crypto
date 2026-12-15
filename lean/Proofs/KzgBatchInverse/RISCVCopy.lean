import Proofs.KzgBatchInverse.RISCVTest
import Proofs.KzgBatchInverse.Copy

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

def oneWord (k : Transfer) (off : Addr) : List Op :=
  match k with
  | .output => [scalar (.load .double 28 2 off) 2,scalar (.store .double 28 22 off) 4]
  | .product => [scalar (.load .double 28 2 (32#64+off)) 2,scalar (.store .double 28 2 off) 2]
  | .inverse => [scalar (.load .double 28 2 off) 2,scalar (.store .double 28 2 (32#64+off)) 2]

def stepSize (k : Transfer) : Addr := match k with
  | .output => 6#64
  | _ => 4#64

def moved (k : Transfer) (s : CPU) (off : Addr) : CPU :=
  let x := s.mem.read64 (k.source (s.reg 2#5) + off)
  {s with regs := (s.put 28#5 x).regs, pc := s.pc + stepSize k,
          mem := s.mem.write64 (k.dest (s.reg 2#5) (s.reg 22#5) + off) x}

theorem move_effect (k : Transfer) (s : CPU) (off : Addr) :
    execute (oneWord k off) s = moved k s off := by
  cases k <;> simp (config := {decide := true}) [oneWord,moved,Transfer.source,Transfer.dest,
    stepSize,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,BitVec.add_assoc,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]

def copyBlock (k : Transfer) :=
  oneWord k 0#64 ++ oneWord k 8#64 ++ oneWord k 16#64 ++ oneWord k 24#64
def saveInverse := span 100 8
def backJump := span 108 1

theorem copy_bytes :
    savePrefix = copyBlock .output ∧ saveOutput = copyBlock .output ∧
    saveProduct = copyBlock .product ∧ saveInverse = copyBlock .inverse ∧
    backStep = saveInverse ++ backJump := by decide +kernel

def movedBlock (k : Transfer) (s : CPU) :=
  (moved k (moved k (moved k (moved k s 0#64) 8#64) 16#64) 24#64)

theorem block_effect (k : Transfer) (s : CPU) :
    execute (copyBlock k) s = movedBlock k s := by

  simp only [copyBlock,append_ops,move_effect,movedBlock]

structure Copied (k : Transfer) (s t : CPU) : Prop where
  pc : t.pc = s.pc + (match k with | .output => 24#64 | _ => 16#64)
  stable : ∀ r : BitVec 5, r ≠ 28#5 → t.reg r = s.reg r
  memory : t.mem = copiedMemory 4 s.mem (k.source (s.reg 2#5)) (k.dest (s.reg 2#5) (s.reg 22#5))

theorem copy_effects (k : Transfer) (s : CPU) : Copied k s (execute (copyBlock k) s) := by
  rw [block_effect]
  constructor
  · cases k <;> simp [movedBlock,moved,stepSize,BitVec.add_assoc]
  · intro r h
    have ne : 28 ≠ r.toNat := fun e => h (BitVec.eq_of_toNat_eq e.symm)
    simp (config := {decide := true}) [movedBlock,moved,CPU.reg,CPU.put,ne]
  · simp (config := {decide := true}) [movedBlock,moved,CPU.reg,CPU.put,copiedMemory,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.RISCV64
