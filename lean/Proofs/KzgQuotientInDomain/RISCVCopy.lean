import Proofs.KzgQuotientInDomain.RISCVRegisters

namespace Crypto.Kzg.QuotientInDomain.RISCV64

open Crypto.Kzg.BatchInverse (Stored residue stored_transfer)
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000


open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

def pair (off : Addr) :=
  [scalar (.load .double 28 2 (32#64+off)) 2,scalar (.store .double 28 9 off) 4]

def moved (s : CPU) (off : Addr) : CPU :=
  let x := s.mem.read64 (s.reg 2#5 + (32#64+off))
  {s with regs := (s.put 28#5 x).regs, pc := s.pc + 6#64,mem := s.mem.write64 (s.reg 9#5 + off) x}

theorem pair_effect (s : CPU) (off : Addr) : execute (pair off) s = moved s off := by
  simp (config := {decide := true}) [pair,moved,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,BitVec.add_assoc,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store]

attribute [local irreducible] moved

theorem copy_pairs : copy = pair 0 ++ pair 8 ++ pair 16 ++ pair 24 := by decide +kernel

structure Copied (s t : CPU) : Prop where
  pc : t.pc = s.pc + 24#64
  stable : ∀ r : BitVec 5, r ≠ 28#5 → t.reg r = s.reg r
  memory : t.mem = copiedMemory 4 s.mem (s.reg 2#5 + 32#64) (s.reg 9#5)

theorem copy_effect (s : CPU) : Copied s (execute copy s) := by
  rw [copy_pairs]
  have append (a b : List Op) : execute (a ++ b) s = execute b (execute a s) := List.foldl_append ..
  rw [append,append,append,pair_effect,pair_effect,pair_effect,pair_effect]
  constructor
  · simp [moved,BitVec.add_assoc]
  · intro r h
    have ne : 28 ≠ r.toNat := fun e => h (BitVec.eq_of_toNat_eq e.symm)
    simp (config := {decide := true}) [moved,CPU.reg,CPU.put,ne]
  · simp (config := {decide := true}) [moved,CPU.reg,CPU.put,copiedMemory,BitVec.add_assoc]

theorem Copied.stored {origin s t : CPU} (c : Copied s t)
    (r : Registers origin s) (l : Layout (request origin) (layoutAt origin)) :
    Stored (request origin).dest (s.mem) (t.mem)
      (residue (s.mem) (acc (layoutAt origin)).base) := by
  rw [c.memory,r.stack,r.dest]
  exact stored_transfer s.mem (acc (layoutAt origin)) (request origin).dest l.accumulator.valid l.result.valid rfl rfl
    (l.locals (a := (request origin).dest) (fun _ hp => .inr (.inr hp))).2

end Crypto.Kzg.QuotientInDomain.RISCV64
