import Proofs.BlsPairingCheck.RISCVProbeRead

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

def testEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations testWord s)

theorem Reading.step (p : Reading q l i j s) (eff : ReadResult l i n k s t)
    (fit : j < q.words) : Reading q l i (j+1) t := by
  constructor
  · rw [eff.addr,p.addr]
    exact word_next _ _
  · rw [eff.value,p.value,p.addr,eff.same]
    rfl
  · rw [eff.count,p.count,show q.words-j = q.words-(j+1)+1 by omega,dec_remaining]

theorem test_bound (s : Crypto.RISCV64.CPU) : (testEvents s).length ≤ 5 :=
  (by decide : 5 ≤ 5)

theorem test_public (_h : TestReady s) (_g : TestReady t)
    (pc : s.pc = t.pc) (addr : s.reg 29 = t.reg 29) :
    testEvents s = testEvents t := by
  have form (z : CPU) : testEvents z = nativeEvents
      [[.fetch z.pc 4,.read (z.reg 29) .double],[.fetch (z.pc+4#64) 4],
       [.fetch (z.pc+8#64) 2],[.fetch (z.pc+10#64) 2],[.fetch (z.pc+12#64) 4]] := by
    simp (config := {decide := true}) [testEvents,testWord,observations,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Instruction.step,
      CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]
    rfl
  rw [form s,form t,pc,addr]

#print axioms Reading.step
#print axioms test_bound
#print axioms test_public

end Crypto.BlsPairingCheck.RISCV64
