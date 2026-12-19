import Proofs.BlsPairingCheck.RISCVPairs
import Proofs.BlsPairingCheck.RISCVFinal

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

theorem Entered.final_pair (h : Related start other)
    (c d : BlsFinalExponentiation.RISCV64.Invocation (finalBase start.pc)) (size : c.size = d.size)
    (one : c.ambient = sc) (two : d.ambient = rc)
    (a : Entered start sc l i k .final c.cpu) (b : Entered other rc l i k .final d.cpu) :
    ∃ u v es, es.length ≤ BlsFinalExponentiation.RISCV64.stepBound ∧
      Path start sc c.cpu es u ∧ Path other rc d.cpu es v ∧
      BlsFinalExponentiation.RISCV64.NativeResult c u ∧ BlsFinalExponentiation.RISCV64.NativeResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : FinalArgs l c.cpu := a.args
  have ar : FinalArgs l d.cpu := b.args
  have same : BlsFinalExponentiation.RISCV64.SamePublic c d :=
    ⟨stackEq,linkEq,al.input.trans ar.input.symm,al.work.trans ar.work.symm,al.output.trans ar.output.symm,size⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsFinalExponentiation.RISCV64.paired c d same
  rw [one] at left
  rw [two] at right
  exact ⟨u,v,es,limit,.final c.pc a.perm left,
    .final (d.pc.trans (congrArg finalBase h.pc)) b.perm right,p,q⟩

#print axioms Entered.final_pair

end Crypto.BlsPairingCheck.RISCV64
