import Proofs.BlsPairingCheck.RISCVPairs
import Proofs.BlsPairingCheck.RISCVMiller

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

theorem Placed.miller (m : Placed start s) (pc : s.pc = millerBase start.pc) :
    BlsMillerLoop.RISCV64.Mapped s s := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [miller_address pc]
    exact m.image (.miller i)
  · rw [miller_address pc]
    exact m.exec (.miller i)
  · rw [miller_address pc]
    exact m.even (.miller i)

theorem Entered.miller_pair (h : Related start other)
    {ys : List BlsMillerLoop.Pair} {answer : Bool} {xs : List Pair} {f : EthLib.Cryptography.Bls.Fp12}
    (c : BlsMillerLoop.RISCV64.Entry s) (d : BlsMillerLoop.RISCV64.Entry t)
    (a : Entered start sc l i ys.length .miller s) (b : Entered other rc l i ys.length .miller t)
    (x : Scan l answer xs (memory s) f ys) (y : Scan l answer xs (memory t) f ys) :
    ∃ u v es, es.length ≤ BlsMillerLoop.RISCV64.instructionBound ys.length ∧
      Path start sc s es u ∧ Path other rc t es v ∧
      BlsMillerLoop.RISCV64.Outcome s u ys ∧ BlsMillerLoop.RISCV64.Outcome t v ys := by
  obtain ⟨stackEq,linkEq,pcEq⟩ := Entered.common h a b
  have al : MillerArgs l ys.length s := a.args
  have ar : MillerArgs l ys.length t := b.args
  have same := al.same ar x.balance.size pcEq stackEq linkEq
  obtain ⟨u,v,es,limit,left,right,p,q⟩ :=
    BlsMillerLoop.RISCV64.serial c d same (al.entry x) (ar.entry y)
  rw [al.buffers x.balance.size] at limit
  exact ⟨u,v,nativeEvents es,by simpa only [nativeEvents,List.length_map] using limit,
    .miller a.target a.perm (a.placed.miller a.target) left,
    .miller b.target b.perm (b.placed.miller b.target) right,p,q⟩

#print axioms Placed.miller
#print axioms Entered.miller_pair

end Crypto.BlsPairingCheck.RISCV64
