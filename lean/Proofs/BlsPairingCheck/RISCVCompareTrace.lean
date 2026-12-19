import Proofs.BlsPairingCheck.RISCVCompareAccess
import Proofs.BlsPairingCheck.RISCVCompareStep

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

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}


def cmpEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations compareWord s)

theorem cmp_limit (s : Crypto.RISCV64.CPU) : (cmpEvents s).length ≤ 8 :=
  (by decide : 8 ≤ 8)

theorem CheckReady.effect (_h : CheckReady s) (p : Pointers l i n k s) :
    Compared l i n k s (runDecoded compareWord s) :=
  compare_step p

theorem cmp_public (_h : CheckReady s) (_g : CheckReady t)
    (pc : s.pc = t.pc)
    (left : s.reg 29 = t.reg 29) (right : s.reg 30 = t.reg 30) :
    cmpEvents s = cmpEvents t := by
  have form (z : CPU) : cmpEvents z = nativeEvents
      [[.fetch z.pc 4,.read (z.reg 29) .double],[.fetch (z.pc+4#64) 4,.read (z.reg 30) .double],
       [.fetch (z.pc+8#64) 4],[.fetch (z.pc+12#64) 4],[.fetch (z.pc+16#64) 2],
       [.fetch (z.pc+18#64) 2],[.fetch (z.pc+20#64) 2],[.fetch (z.pc+22#64) 4]] := by
    simp (config := {decide := true}) [cmpEvents,compareWord,observations,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Instruction.step,
      CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]
    rfl
  rw [form s,form t,pc,left,right]

theorem CheckReady.grants (h : CheckReady s) : DataGrants compareWord s := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · change ((Crypto.RISCV64.Access.read (s.reg 29 + 0#64) .double).permitted s.mem && true) = true
    simpa [CheckRead] using h.left
  · let u := (scalar (.load .double 6 29 0) 4).step s
    change ((Crypto.RISCV64.Access.read (u.reg 30 + 0#64) .double).permitted u.mem && true) = true
    have same : u.reg 30 = s.reg 30 := by
      simp (config := {decide := true}) [u,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put]
    rw [same,BitVec.add_zero,Bool.and_true]
    exact h.right

#print axioms cmp_limit
#print axioms CheckReady.effect
#print axioms cmp_public
#print axioms CheckReady.grants

end Crypto.BlsPairingCheck.RISCV64
