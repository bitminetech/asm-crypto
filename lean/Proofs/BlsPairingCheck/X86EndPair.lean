import Proofs.BlsPairingCheck.X86Pairs
import Proofs.BlsPairingCheck.X86Final

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

theorem Entered.final_pair (h : Related start other)
    (c d : BlsFinalExponentiation.X86_64.Invocation (finalBase start.rip)) (size : c.size = d.size)
    (one : Subset c.authority auth) (two : Subset d.authority rights)
    (a : Entered start auth l i k .final c.cpu) (b : Entered other rights l i k .final d.cpu) :
    ∃ u v es, es.length ≤ BlsFinalExponentiation.X86_64.traceBound ∧
      Path start auth c.cpu es u ∧ Path other rights d.cpu es v ∧
      BlsFinalExponentiation.X86_64.NativeResult c u ∧ BlsFinalExponentiation.X86_64.NativeResult d v := by
  obtain ⟨stackEq,linkEq,_⟩ := Entered.common h a b
  have al : FinalArgs l c.cpu := a.args
  have ar : FinalArgs l d.cpu := b.args
  have same : BlsFinalExponentiation.X86_64.SamePublic c d :=
    ⟨size,al.input.trans ar.input.symm,al.work.trans ar.work.symm,al.output.trans ar.output.symm,stackEq,linkEq⟩
  obtain ⟨u,v,es,left,right,p,q,limit⟩ := BlsFinalExponentiation.X86_64.paired c d same
  exact ⟨u,v,es,limit,.final one a.target left,.final two b.target right,p,q⟩

#print axioms Entered.final_pair

end Crypto.BlsPairingCheck.X86_64
