import Proofs.BlsFastAggregateVerifyCached.RISCVInvoke
import Proofs.BlsFastAggregateVerifyCached.Pushed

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

variable {site : CallSite}

theorem call_frame (_v : Space l (stack a) msg dst)
    (h : Entered site base s t) (_sp : s.reg 2#5 = (stack a).body) :
    Pushed (stack a) (memory s) (memory t) := by

  have eq : memory t = memory s := h.memory
  rw [eq]
  exact ⟨.refl _,fun _ _ => rfl⟩

theorem call_stack (h : Entered site base s t) (sp : s.reg 2#5 = (stack a).body) :
    t.reg 2#5 = (stack a).child := by
  rw [h.stack,sp]
  simp [Stack.child,stack]

variable (h : CallAccess l msg dst base a)

#print axioms call_frame
#print axioms call_stack

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
