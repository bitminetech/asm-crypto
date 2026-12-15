import Proofs.BlsAggregateKeys.RISCVPrepare
import Proofs.BlsG1Mul.RISCVStandardCopyReplay

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix copyTrace roundCopy)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def zeroTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => zeroTrace s n ++ observations zeroRound (cleared s n)

theorem zero_grants (s : CPU)
    (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants zeroRound s := by
  simpa (config := {decide := true}) [zeroRound, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, write] using write


theorem zero_path (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 122#64) (count : s.reg 7#5 = 6#64)
    (rights : ∀ i < 6,
      (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ 6) :
    Replay (imagesAt entry) s (zeroTrace s n) (cleared s n) := by
  have checked : Crypto.RISCV64.Linked.checkFragment (imagesAt entry) .main 122 zeroRound = true := by
    rw [← writeZ_bytes]
    exact (fragments entry).2.2.2.2.2.2.1
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have path := ih (by omega)
    have p := clear_effect s count n (by omega)
    have start : (cleared s n).pc = entry.pc + 122#64 := by
      rw [p.pc, if_neg (by omega : n ≠ 6),pc]
    have write : (Access.write ((cleared s n).reg 30) .double).permitted (cleared s n).mem = true := by
      rw [p.target]
      exact path.keeps_access _ (rights n (by omega))
    exact path.append (fragment_replay checked start (path.keeps_code loaded)
      (path.keeps_exec executable) (zero_grants _ write))

end Crypto.BlsAggregateKeys.RISCV64
