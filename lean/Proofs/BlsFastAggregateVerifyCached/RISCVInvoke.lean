import Proofs.BlsFastAggregateVerifyCached.RISCVHitPair
import Proofs.BlsFastAggregateVerifyCached.RISCVEntered
import Proofs.BlsFastAggregateVerifyCached.Answer
import Proofs.BlsFastAggregateVerifyCached.Protection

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
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

abbrev CallAccess := CompareAccess
variable (h : CallAccess l msg dst base a)
def calling (base : Address) (site : CallSite) (s : CPU) := entered site base s

include h in
theorem CallAccess.pair (q : CallAccess l msg dst base b)
    (site : CallSite)
    (lhs : Effect l (stack a) (memory a) (memory s))
    (rhs : Effect l (stack b) (memory b) (memory t))
    (ps : s.pc = base+BitVec.ofNat 64 site.start)
    (pt : t.pc = base+BitVec.ofNat 64 site.start)
    : ∃ e, List.length e = site.arguments.length + 1 ∧
        Replay base s e (calling base site s) ∧
        Replay base t e (calling base site t) := by
  have is := h.entry.image s lhs
  have it := q.entry.image t rhs
  exact invoke_paired site s t ps pt is it (h.entry.code s lhs) (q.entry.code t rhs)

#print axioms CallAccess.pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
