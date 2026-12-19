import Proofs.BlsPairingCheck.X86Pairs
import Proofs.BlsPairingCheck.X86Miller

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

theorem Entered.miller_pair (h : Related start other)
    {ys : List BlsMillerLoop.Pair} {answer : Bool} {xs : List Pair} {f : EthLib.Cryptography.Bls.Fp12}
    {inner inner' : Authority} (one : Subset inner auth) (two : Subset inner' rights)
    (c : BlsMillerLoop.X86_64.Entry s inner) (d : BlsMillerLoop.X86_64.Entry t inner')
    (a : Entered start auth l i ys.length .miller s) (b : Entered other rights l i ys.length .miller t)
    (x : Scan l answer xs (memory s) f ys) (y : Scan l answer xs (memory t) f ys) :
    ∃ u v es, es.length ≤ BlsMillerLoop.X86_64.instructionBound ys.length ∧
      Path start auth s es u ∧ Path other rights t es v ∧
      BlsMillerLoop.X86_64.Outcome s u ys ∧ BlsMillerLoop.X86_64.Outcome t v ys := by
  obtain ⟨stackEq,linkEq,pcEq⟩ := Entered.common h a b
  have al : MillerArgs l ys.length s := a.args
  have ar : MillerArgs l ys.length t := b.args
  have same := al.same ar x.balance.size pcEq stackEq linkEq
  obtain ⟨u,v,es,limit,left,right,p,q⟩ :=
    BlsMillerLoop.X86_64.serial c d same (al.entry x) (ar.entry y)
  rw [al.buffers x.balance.size] at limit
  exact ⟨u,v,es,limit,.miller one a.target left,.miller two b.target right,p,q⟩

#print axioms Entered.miller_pair

end Crypto.BlsPairingCheck.X86_64
