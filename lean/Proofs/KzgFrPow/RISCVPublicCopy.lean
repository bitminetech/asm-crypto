import Proofs.KzgFrPow.RISCVCopyPath

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64 (copyLoop copyIterations copy_effect copy_step_cursors copiedStep)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (observations)

private theorem copy_cycle_public_events (s : CPU) :
    observations copyLoop s =
      [[.fetch s.pc 4, .read (s.reg 29#5) .double], [.fetch (s.pc + 4#64) 4, .write (s.reg 30#5) .double],
        [.fetch (s.pc + 8#64) 2], [.fetch (s.pc + 10#64) 2], [.fetch (s.pc + 12#64) 2],
        [.fetch (s.pc + 14#64) 4]] := by
  simp (config := {decide := true}) [copyLoop, observations, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    CPU.advance, CPU.put, CPU.reg, CPU.write, BitVec.add_assoc]

structure PublicCopy (s t : CPU) : Prop where
  pc : s.pc = t.pc
  source : s.reg 29#5 = t.reg 29#5
  destination : s.reg 30#5 = t.reg 30#5
  count : s.reg 7#5 = t.reg 7#5

theorem copy_events_public (n : Nat) {s t : CPU} (same : PublicCopy s t) : copyEvents n s = copyEvents n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have once : observations copyLoop s = observations copyLoop t := by
      rw [copy_cycle_public_events, copy_cycle_public_events, same.pc, same.source, same.destination]
    have after : PublicCopy (run copyLoop s) (run copyLoop t) := by
      have effect (u : CPU) : run copyLoop u = copiedStep u := by
        rw [← copy_effect]
        rfl
      rw [effect, effect]
      obtain ⟨a, b, c⟩ := copy_step_cursors s
      obtain ⟨d, e, f⟩ := copy_step_cursors t
      refine ⟨?_, a.trans ((congrArg (· + 8#64) same.source).trans d.symm),
        b.trans ((congrArg (· + 8#64) same.destination).trans e.symm),
        c.trans ((congrArg (· - 1#64) same.count).trans f.symm)⟩
      change (if s.reg 7#5 = 1#64 then s.pc + 18#64 else s.pc) = _
      change _ = (if t.reg 7#5 = 1#64 then t.pc + 18#64 else t.pc)
      rw [same.pc, same.count]
    exact congrArg₂ List.append once (ih after)

end Crypto.Kzg.FrPow.RISCV64
