import Proofs.BlsKeyCacheFill.RISCVArgs

import Proofs.BlsKeyCacheFill.Writeback

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

structure Steady (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  keys : t.reg 9#5 = s.reg 9#5
  index : t.reg 18#5 = s.reg 18#5
  bound : t.reg 20#5 = s.reg 20#5
  cache : t.reg 19#5 = s.reg 19#5
  key : t.reg 25#5 = s.reg 25#5
  entry : t.reg 26#5 = s.reg 26#5

theorem Steady.trans {s t u : CPU} (a : Steady s t) (b : Steady t u) : Steady s u :=
  ⟨b.stack.trans a.stack,
    b.keys.trans a.keys,
    b.index.trans a.index,
    b.bound.trans a.bound,
    b.cache.trans a.cache,
    b.key.trans a.key,
    b.entry.trans a.entry⟩

structure Branch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 27#5 = 0#64 then 4#64 else 38#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

theorem branch_effect (s : CPU) : Branch s (execute branch s) := by
  by_cases h : s.regs[27] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [store_bytes.1,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h,BitVec.add_assoc]

theorem key_head (s : CPU) :
    let t := execute keyStart s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+10#64 ∧ t.reg 29#5 = s.reg 25#5 ∧
      t.reg 30#5 = s.reg 26#5 + 8#64 ∧ t.reg 7#5 = 6#64 ∧
      t.reg 27#5 = s.reg 10#5 := by
  rw [copy_bytes.1]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

theorem point_head (s : CPU) :
    let t := execute pointStart s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ t.reg 29#5 = s.reg 2#5 ∧
      t.reg 30#5 = s.reg 26#5 + 56#64 ∧ t.reg 7#5 = 12#64 ∧
      t.reg 27#5 = s.reg 27#5 := by
  rw [copy_bytes.2.2.1]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

theorem tag_effect (s : CPU) (v : Word) :
    let t := execute (storeStatus v) s
    t.mem = s.mem.write64 (s.reg 26#5) v ∧ t.pc = s.pc+6#64 ∧ Steady s t := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  case refine_3 => constructor <;> simp (config := {decide := true}) [storeStatus,CPU.write,Crypto.RISCV64.Width.store,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [storeStatus,CPU.write,Crypto.RISCV64.Width.store,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

theorem iterate_effect (s : CPU) :
    execute iterate s = {(s.put 18#5 (s.reg 18#5+1#64)) with pc := s.pc-158#64} := by
  rw [store_bytes.2.2.2]
  simp (config := {decide := true}) [BitVec.sub_eq_add_neg,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.RISCV64
