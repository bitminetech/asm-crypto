import Proofs.BlsKeyCacheFill.RISCVStatus
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure Compared (s t : CPU) (lo hi acc remaining pc : Word) : Prop where
  atPC : t.pc = pc
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  index : t.reg 18#5 = s.reg 18#5
  cache : t.reg 19#5 = s.reg 19#5
  bound : t.reg 20#5 = s.reg 20#5
  keys : t.reg 9#5 = s.reg 9#5
  key : t.reg 25#5 = s.reg 25#5
  entry : t.reg 26#5 = s.reg 26#5
  lhs : t.reg 29#5 = lo
  rhs : t.reg 30#5 = hi
  diff : t.reg 5#5 = acc
  count : t.reg 7#5 = remaining

theorem compare_initial (s : CPU) :
    Compared s (execute compareStart s) (s.reg 26#5 + 8#64) (s.reg 25#5) 0#64 6#64 (s.pc + 10#64) := by
  rw [compare_bytes.1]
  constructor <;> simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

def body := span 38 7
def back := span 45 1

theorem word_bytes : compareWord = body ++ back ∧
    body = [scalar (.load .double 6 29 0) 4,scalar (.load .double 28 30 0) 4,
      scalar (.xor 6 6 28) 4,scalar (.or 5 5 6) 4,scalar (.addi 29 29 8) 2,
      scalar (.addi 30 30 8) 2,scalar (.addi 7 7 (-1#64)) 2] ∧
    back = [scalar (.branch .ne 7 0 (-22#64)) 4] := by decide +kernel

theorem back_effect (s : CPU) :
    execute back s = {s with pc := s.pc + if s.reg 7#5 = 0#64 then 4#64 else -22#64} := by
  rw [word_bytes.2.2]
  by_cases h : s.regs[7] = 0#64
  all_goals simp (config := {decide := true}) [h,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg]

theorem body_effect (s : CPU) :
    Compared s (execute body s) (s.reg 29#5 + 8#64) (s.reg 30#5 + 8#64)
      (s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5))) (s.reg 7#5 - 1#64)
      (s.pc + 22#64) := by
  rw [word_bytes.2.1]
  constructor <;> simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem Compared.finish {s t : CPU} {a b c n p : Word} (h : Compared s t a b c n p) :
    Compared s (execute back t) a b c n (p + if n = 0#64 then 4#64 else -22#64) := by
  rw [back_effect]
  refine ⟨?_,h.memory,h.stack,h.index,h.cache,h.bound,h.keys,h.key,h.entry,h.lhs,h.rhs,h.diff,h.count⟩
  simp only [h.atPC,h.count]

theorem compare_next (s : CPU) :
    Compared s (execute compareWord s) (s.reg 29#5 + 8#64) (s.reg 30#5 + 8#64)
      (s.reg 5#5 ||| (s.mem.read64 (s.reg 29#5) ^^^ s.mem.read64 (s.reg 30#5))) (s.reg 7#5 - 1#64)
      (if s.reg 7#5 = 1#64 then s.pc + 26#64 else s.pc) := by
  rw [word_bytes.1]
  have splitBody : execute (body ++ back) s = execute back (execute body s) := by simp only [execute,List.foldl_append]
  rw [splitBody]
  have h := (body_effect s).finish
  have e : s.pc + 22#64 + (if s.reg 7#5 - 1#64 = 0#64 then 4#64 else -22#64) =
      (if s.reg 7#5 = 1#64 then s.pc + 26#64 else s.pc) := by
    split <;> split <;> bv_omega
  rw [e] at h
  exact h

end Crypto.BlsKeyCacheFill.RISCV64
