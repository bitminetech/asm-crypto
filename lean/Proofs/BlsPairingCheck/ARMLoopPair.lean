import Proofs.BlsPairingCheck.ARMPairs
import Proofs.BlsPairingCheck.ARMMiller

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

theorem Entered.miller_pair (h : Related start other)
    {ys : List BlsMillerLoop.Pair} {answer : Bool} {xs : List Pair} {f : EthLib.Cryptography.Bls.Fp12}
    (c : BlsMillerLoop.ARM64.Entry (millerBase start.pc) s) (d : BlsMillerLoop.ARM64.Entry (millerBase start.pc) t)
    (a : Entered start l i ys.length .miller s) (b : Entered other l i ys.length .miller t)
    (x : Scan l answer xs (memory s) f ys) (y : Scan l answer xs (memory t) f ys) :
    ∃ u v es, es.length ≤ BlsMillerLoop.ARM64.instructionBound ys.length ∧
      Path start.pc s es u ∧ Path other.pc t es v ∧
      BlsMillerLoop.ARM64.Outcome s u ys ∧ BlsMillerLoop.ARM64.Outcome t v ys := by
  obtain ⟨stackEq,linkEq,pcEq⟩ := Entered.common h a b
  have al : MillerArgs l ys.length s := a.args
  have ar : MillerArgs l ys.length t := b.args
  have same := al.same ar x.balance.size pcEq stackEq linkEq
  obtain ⟨u,v,es,limit,left,right,p,q⟩ :=
    BlsMillerLoop.ARM64.serial c d same (al.entry x) (ar.entry y)
  rw [al.buffers x.balance.size] at limit
  have back := lift_miller (base := start.pc) right
  exact ⟨u,v,es,limit,lift_miller left,path_base h.pc back,p,q⟩

#print axioms Entered.miller_pair

end Crypto.BlsPairingCheck.ARM64
