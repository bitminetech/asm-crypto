import Proofs.BlsPairingCheck.ARMPairs
import Proofs.BlsPairingCheck.ARMFinal

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

theorem Entered.final_pair (h : Related start other)
    (c d : BlsFinalExponentiation.ARM64.Invocation (finalBase start.pc)) (size : c.size = d.size)
    (a : Entered start l i k .final c.cpu) (b : Entered other l i k .final d.cpu) :
    ∃ u v es, es.length ≤ BlsFinalExponentiation.ARM64.stepBound ∧
      Path start.pc c.cpu es u ∧ Path other.pc d.cpu es v ∧
      BlsFinalExponentiation.ARM64.NativeResult c u ∧ BlsFinalExponentiation.ARM64.NativeResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : FinalArgs l c.cpu := a.args
  have ar : FinalArgs l d.cpu := b.args
  have same : BlsFinalExponentiation.ARM64.SamePublic c d :=
    ⟨stackEq,linkEq,al.input.trans ar.input.symm,al.work.trans ar.work.symm,al.output.trans ar.output.symm,size⟩
  obtain ⟨u,v,es,limit,left,right,p,q⟩ := BlsFinalExponentiation.ARM64.paired c d same
  have back := lift_final (base := start.pc) right
  exact ⟨u,v,es,limit,lift_final left,path_base h.pc back,p,q⟩

#print axioms Entered.final_pair

end Crypto.BlsPairingCheck.ARM64
