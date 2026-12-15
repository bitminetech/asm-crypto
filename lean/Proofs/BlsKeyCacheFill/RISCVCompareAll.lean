import Proofs.BlsKeyCacheFill.RISCVCompare
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

theorem Compared.stepWord {s t : CPU} {a b c n p : Word} (h : Compared s t a b c n p) :
    Compared s (execute compareWord t) (a+8#64) (b+8#64)
      (c ||| (s.mem.read64 a ^^^ s.mem.read64 b)) (n-1#64)
      (if n = 1#64 then p+26#64 else p) := by
  have k := compare_next t
  rw [h.lhs,h.rhs,h.memory,h.diff,h.count,h.atPC] at k
  exact ⟨k.atPC,k.memory.trans h.memory,k.stack.trans h.stack,k.index.trans h.index,
    k.cache.trans h.cache,k.bound.trans h.bound,k.keys.trans h.keys,k.key.trans h.key,
    k.entry.trans h.entry,k.lhs,k.rhs,k.diff,k.count⟩

def comparison (s : CPU) := execute compareWord (execute compareWord (execute compareWord (execute compareWord (execute compareWord (execute compareWord (execute compareStart s))))))

theorem compare_all (s : CPU) :
    Compared s (comparison s) (s.reg 26#5 + 56#64) (s.reg 25#5 + 48#64)
      (compareAt s.mem (s.reg 26#5) (s.reg 25#5)) 0#64 (s.pc+36#64) := by
  have h := (compare_initial s).stepWord.stepWord.stepWord.stepWord.stepWord.stepWord
  simpa [comparison,compareAt,difference,readWords,BitVec.add_assoc] using h

theorem compare_end (s : CPU) :
    execute compareEnd s = {s with pc := s.pc + if s.reg 5#5 = 0#64 then 84#64 else 4#64} := by
  rw [compare_bytes.2.2]
  by_cases h : s.regs[5] = 0#64
  all_goals simp (config := {decide := true}) [h,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg]

end Crypto.BlsKeyCacheFill.RISCV64
