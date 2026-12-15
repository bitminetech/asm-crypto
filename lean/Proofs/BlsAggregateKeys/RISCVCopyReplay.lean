import Proofs.BlsAggregateKeys.RISCVCopyMemory
import Proofs.BlsG1Mul.RISCVStandardCopyReplay

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def blockTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => blockTrace s n ++ observations roundCopy (copyPrefix s n)

theorem copy_prefix_replay {ι : Type} {images : Crypto.RISCV64.Linked.Images ι}
    {r : ι} {off : Nat} (checked : Crypto.RISCV64.Linked.checkFragment images r off roundCopy = true)
    (point : Bool) (s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded images s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      (images.bytes r) (images.address r) s)
    (pc : s.pc = images.address r + BitVec.ofNat 64 off) (count : s.reg 7#5 = BitVec.ofNat 64 (limbs point))
    (rights : ∀ i < limbs point,
      (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ limbs point) :
    Replay images s (blockTrace s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let mid := copyPrefix s n
    have path := ih (by omega)
    have p := copy_prefix_registers point s count n (by omega)
    have start : mid.pc = images.address r + BitVec.ofNat 64 off := by
      change mid.pc = images.address r + BitVec.ofNat 64 off
      rw [p.pc, if_pos (by omega : n < limbs point), BitVec.add_zero, pc]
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
end Crypto.BlsAggregateKeys.RISCV64
