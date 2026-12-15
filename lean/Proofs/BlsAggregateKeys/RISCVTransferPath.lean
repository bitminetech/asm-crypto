import Proofs.BlsAggregateKeys.RISCVPrefix

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem copy_grants (s : CPU)
    (read : (Access.read (s.reg 12#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 13#5) .double).permitted s.mem = true) :
    DataGrants repeatWord s := by
  simpa (config := {decide := true}) [repeatWord,transfer,testLimit, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, read, write] using And.intro read write


def transferTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => transferTrace s n ++ observations repeatWord (copied s n)

theorem transfer_path (entry s : CPU)
    (code : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      Crypto.BlsAggregateKeys.Image.riscvInstructions entry.pc s)
    (pc : s.pc = entry.pc + 160#64)
    (rights : ∀ i < 18,
      (Access.read (s.reg 12 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 13 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (proved : ∀ i ≤ 18, Copied s (copied s i) i) (n : Nat) (bound : n ≤ 18) :
    Replay (imagesAt entry) s (transferTrace s n) (copied s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let mid := copied s n
    have path := ih (by omega)
    have p := proved n (by omega)
    have atLoop : mid.pc = entry.pc + 160#64 := by
      rw [p.pc,if_neg (by omega : n ≠ 18),pc]
    have allowed := rights n (by omega)
    have read : (Access.read (mid.reg 12) .double).permitted mid.mem = true := by
      rw [p.source]
      exact path.keeps_access _ allowed.1
    have write : (Access.write (mid.reg 13) .double).permitted mid.mem = true := by
      rw [p.target]
      exact path.keeps_access _ allowed.2
    have step := fragment_replay (repeat_sites entry).2 atLoop (path.keeps_code code)
      (path.keeps_exec executable) (copy_grants mid read write)
    exact path.append step

end Crypto.BlsAggregateKeys.RISCV64
