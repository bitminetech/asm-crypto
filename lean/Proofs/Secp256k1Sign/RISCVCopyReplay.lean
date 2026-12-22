import Proofs.Secp256k1Sign.RISCVCopyLoop
import Proofs.Secp256k1Sign.RISCVGrants

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Copy (dest source offset)

set_option maxRecDepth 60000
set_option maxHeartbeats 35000000

theorem copy_checked (base : Addr) :
    checkFragment (program base) () 0x966 copyCode = true := by
  change checkFragment (program 0) () 0x966 copyCode = true
  decide +kernel

set_option maxHeartbeats 1600000

structure CopyAccess (s : CPU) : Prop where
  saved : ∀ i < 8, (Access.read (dest (s.reg 2) i) .double).permitted s.mem = true
  candidate : ∀ i < 8, (Access.read (source (s.reg 2) i) .double).permitted s.mem = true
  store : ∀ i < 8, (Access.write (dest (s.reg 2) i) .double).permitted s.mem = true

private theorem copy_data (s : CPU) (i : Nat) (cursor : s.reg 6 = offset (i+1))
    (a : (Access.read (dest (s.reg 2) i) .double).permitted s.mem = true)
    (b : (Access.read (source (s.reg 2) i) .double).permitted s.mem = true)
    (c : (Access.write (dest (s.reg 2) i) .double).permitted s.mem = true) :
    DataGrants copyCode s := by
  change s.regs[6] = offset (i+1) at cursor
  have back : offset (i+1) + 18446744073709551608#64 = offset i := by
    rw [offset,offset,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    simp
  have loc (x : Addr) : s.regs[2] + (offset i + x) = s.regs[2] + (x + offset i) := by
    rw [BitVec.add_comm (offset i)]
  simp (config := {decide := true}) [dest, source, CPU.reg, BitVec.add_assoc] at a b c
  simp (config := {decide := true}) [copyCode,DataGrants,Op.accesses,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,cursor,back,BitVec.add_assoc,loc,a,b,c]

theorem copy_replay {base : Addr} {s : CPU} {b : Bool} (h : CopyReady s b)
    (code : BoundCode base s) (pc : s.pc = base + 0x966#64) (access : CopyAccess s)
    (n : Nat) (hn : n ≤ 8) :
    Replay (program base) s (copyEvents s n) (copyState s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have bound : n < 8 := by omega
    have path := ih (by omega)
    have prev := copy_prefix s b h n (by omega)
    have atPC : (copyState s n).pc = base + 0x966#64 := by
      rw [prev.pc, if_pos bound, BitVec.add_zero, pc]
    have grants : DataGrants copyCode (copyState s n) := by
      apply copy_data _ (7-n)
      · rw [prev.cursor,show 8-n = 7-n+1 by omega]
      · rw [prev.stack]; exact path.keeps_access _ (access.saved _ (by omega))
      · rw [prev.stack]; exact path.keeps_access _ (access.candidate _ (by omega))
      · rw [prev.stack]; exact path.keeps_access _ (access.store _ (by omega))
    have step := fragment_replay (copy_checked base) atPC (path.keeps_code code.loaded)
      (path.keeps_exec code.exec) grants
    exact path.append step

end Crypto.Secp256k1.Sign.RISCV64
