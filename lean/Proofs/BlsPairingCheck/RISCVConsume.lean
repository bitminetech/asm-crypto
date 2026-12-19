import Proofs.BlsPairingCheck.RISCVRouteTrace
import Proofs.BlsPairingCheck.Counter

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

theorem Cursor.consume_effect (h : Cursor start sc l Route.consume.offset i (n+1) k s) (bound : n < 2^64) :
    Routed l start.pc (i+1) n k (if n = 0 then 212 else 206) s (runDecoded Route.consume.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  have dec : BitVec.ofNat 64 (n+1) + 18446744073709551615#64 = BitVec.ofNat 64 n := dec_signed n
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Route.ops,bump,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,Crypto.RISCV64.Branch.taken,
    work,output,remn,cur,num,pos,BitVec.add_assoc,Layout.next_pair,dec,z,hn]
  all_goals try rfl

#print axioms Cursor.consume_effect

end Crypto.BlsPairingCheck.RISCV64
