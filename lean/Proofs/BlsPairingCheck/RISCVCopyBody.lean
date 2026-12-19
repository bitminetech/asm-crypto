import Proofs.BlsPairingCheck.RISCVCopyStart
import Proofs.BlsFp12CyclotomicPow.RISCVSeedReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.RISCV64 (Branch)

open Crypto.RISCV64 (reg_put reg_advance)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_cycle copy_reg)

set_option backward.isDefEq.respectTransparency true in
theorem word_effect (s : CPU) :
    let t := runDecoded wordCode s
    t.mem = s.mem.write64 (s.reg 30) (s.mem.read64 (s.reg 29)) ∧
    t.reg 29 = s.reg 29 + 8#64 ∧ t.reg 30 = s.reg 30 + 8#64 ∧
    t.reg 7 = s.reg 7 - 1#64 ∧
    t.pc = (if s.reg 7 = 1#64 then s.pc + 18#64 else s.pc) :=
  copy_cycle s

theorem word_reg (s : CPU) (r : Crypto.RISCV64.Reg)
    (a : r ≠ 7#5) (b : r ≠ 28#5) (c : r ≠ 29#5) (d : r ≠ 30#5) :
    (runDecoded wordCode s).reg r = s.reg r :=
  copy_reg s r a b c d

theorem word_grants (s : CPU)
    (read : (Crypto.RISCV64.Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (write : (Crypto.RISCV64.Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants wordCode s :=
  BlsFp12CyclotomicPow.RISCV64.word_copy_grants s read write

theorem word_observations {s t : CPU} (pc : s.pc = t.pc)
    (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5) :
    observations wordCode s = observations wordCode t := by
  have form (q : CPU) : observations wordCode q =
      [[Crypto.RISCV64.Access.fetch q.pc 4, Crypto.RISCV64.Access.read (q.reg 29#5 + 0#64) .double],
       [Crypto.RISCV64.Access.fetch (q.pc + 4#64) 4, Crypto.RISCV64.Access.write (q.reg 30#5 + 0#64) .double],
       [Crypto.RISCV64.Access.fetch (q.pc + 4#64 + 4#64) 2],
       [Crypto.RISCV64.Access.fetch (q.pc + 4#64 + 4#64 + 2#64) 2],
       [Crypto.RISCV64.Access.fetch (q.pc + 4#64 + 4#64 + 2#64 + 2#64) 2],
       [Crypto.RISCV64.Access.fetch (q.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64) 4]] := by
    simp (config := {decide := true}) [wordCode, copyCycle, observations, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar, Op.accesses,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Instruction.step,
        CPU.advance, CPU.reg, CPU.put, BitVec.add_assoc]
  rw [form s, form t, pc, src, dst]

#print axioms word_effect
#print axioms word_reg
#print axioms word_grants
#print axioms word_observations

end Crypto.BlsPairingCheck.RISCV64
