import Proofs.BlsFastAggregateVerifyCached.RISCVScreenPair
import Proofs.BlsFastAggregateVerifyCached.RISCVExit
import Proofs.BlsFastAggregateVerifyCached.Answer

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

theorem Finished.invalid (fit : l.fits)
    (z : Finished l msg base a keys none (traversed l (memory a)) t) (failed : (accumulated l (memory a)) = none) :
    Ready l base false a t := by
  cases z with
  | reject pc r data =>
    exact ⟨pc,r.sp,r.saved,zero_answer fit data.effect data.table.slot data.zero
      (by intro p hp;rw [failed] at hp;contradiction),r.fixed⟩

theorem Screened.cancelled (fit : l.fits) (z : Screened l msg base a keys n (traversed l (memory a)) point t)
    (ok : (accumulated l (memory a)) = some point) (inf : point.isInfinity = true) :
    Ready l base false a t := by
  have r := z.resident
  have pc := z.pc
  rw [if_pos inf] at pc
  refine ⟨pc,r.sp,r.saved,zero_answer fit z.data.effect z.data.table.slot z.data.zero
    ?_,r.fixed⟩
  intro q eq
  obtain rfl := Option.some.inj (ok.symm.trans eq)
  exact inf

#print axioms Finished.invalid
#print axioms Screened.cancelled

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
