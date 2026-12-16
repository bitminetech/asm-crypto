import Proofs.BlsG2Mul.RISCVStandardCopyMemory

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem copy_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants roundCopy s := by
  simpa (config := {decide := true}) [copy_exact.2, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, read, write] using And.intro read write

def copyTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyTrace s n ++ observations roundCopy (copyPrefix s n)

theorem copy_prefix_replay (entry s : CPU) (off : Nat) (site : off = 78 ∨ off = 118)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + BitVec.ofNat 64 off) (count : s.reg 7#5 = 36#64)
    (rights : ∀ i < 36,
      (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ 36) :
    Replay (imagesAt entry) s (copyTrace s n) (copyPrefix s n) := by
  have checked : Crypto.RISCV64.Linked.checkFragment (imagesAt entry) .main off roundCopy = true := by
    rcases site with rfl | rfl
    · rw [← copy_exact.1]
      exact (checked_blocks entry).2.1
    · exact (checked_blocks entry).2.2.2.2.1
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let mid := copyPrefix s n
    have path := ih (by omega)
    have p := copy_prefix_registers s count n (by omega)
    have start : mid.pc = (imagesAt entry).address .main + BitVec.ofNat 64 off := by
      change mid.pc = entry.pc + BitVec.ofNat 64 off
      rw [p.pc, if_pos (by omega : n < 36), BitVec.add_zero, pc]
    have allowed := rights n (by omega)
    have read : (Access.read (mid.reg 29#5) .double).permitted mid.mem = true := by
      rw [p.source]
      exact path.keeps_access _ allowed.1
    have write : (Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [p.dest]
      exact path.keeps_access _ allowed.2
    have step := fragment_replay checked start (path.keeps_code loaded)
      (path.keeps_exec executable) (copy_grants mid read write)
    exact path.append step

#print axioms copy_prefix_replay
end Crypto.BlsG2Mul.Standard.RISCV64
