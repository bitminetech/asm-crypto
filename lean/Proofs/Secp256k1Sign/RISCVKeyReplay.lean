import Proofs.Secp256k1Sign.RISCVKeyLoop
import Proofs.Secp256k1Sign.RISCVGrants

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Copy (dest source offset)

set_option maxRecDepth 60000
set_option maxHeartbeats 35000000

structure KeyAccess (s : CPU) : Prop where
  source : ∀ i < 32, (Access.read (s.reg 9 + BitVec.ofNat 64 i) .byte).permitted s.mem = true
  store : ∀ i < 32, (Access.write (keyDest s + BitVec.ofNat 64 i) .byte).permitted s.mem = true

private theorem key_data (s : CPU) (i : Nat) (cursor : s.reg 6 = BitVec.ofNat 64 i)
    (a : (Access.read (s.reg 9 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (b : (Access.write (keyDest s + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    DataGrants keyCode s := by
  change s.regs[6] = BitVec.ofNat 64 i at cursor
  have loc : BitVec.ofNat 64 i + 121#64 = 121#64 + BitVec.ofNat 64 i := BitVec.add_comm _ _
  simp (config := {decide := true}) [keyDest, CPU.reg, BitVec.add_assoc] at a b
  simp (config := {decide := true}) [keyCode,DataGrants,Op.accesses,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,cursor,BitVec.add_assoc,loc,a,b]

theorem key_replay {base : Addr} {s : CPU} (h : s.reg 6 = 0)
    (apart : Separate32 (s.reg 9) (keyDest s))
    (code : BoundCode base s) (pc : s.pc = base + 0x48c#64) (access : KeyAccess s)
    (n : Nat) (hn : n ≤ 32) :
    Replay (program base) s (keyEvents s n) (keyState s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have bound : n < 32 := by omega
    have path := ih (by omega)
    have prev := key_prefix s h apart n (by omega)
    have atPC : (keyState s n).pc = base + 0x48c#64 := by
      rw [prev.pc, if_pos bound, BitVec.add_zero, pc]
    have grants : DataGrants keyCode (keyState s n) := by
      apply key_data _ n prev.cursor
      · rw [prev.saved 9 (by decide) (by decide)]
        exact path.keeps_access _ (access.source n bound)
      · unfold keyDest
        rw [prev.stack]
        exact path.keeps_access _ (access.store n bound)
    have checked := block_checked base (off := 0x48c) (by decide +kernel) key_copy_bytes
    have step := fragment_replay checked atPC (path.keeps_code code.loaded)
      (path.keeps_exec code.exec) grants
    exact path.append step

end Crypto.Secp256k1.Sign.RISCV64
