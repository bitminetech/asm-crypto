import Proofs.BlsFastAggregateVerifyCached.ARMInvoke
import Proofs.BlsFastAggregateVerifyCached.Pushed

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

variable {site : CallSite}

theorem call_frame (_v : Space l (stack a) msg dst)
    (h : Entered site base s t) (_sp : s.sp = (stack a).body) :
    Pushed (stack a) (memory s) (memory t) := by

  have eq : memory t = memory s := h.memory
  rw [eq]
  exact ⟨.refl _,fun _ _ => rfl⟩

theorem call_stack (h : Entered site base s t) (sp : s.sp = (stack a).body) :
    t.sp = (stack a).child := by
  rw [h.stack,sp]
  simp [Stack.child,stack]

variable (h : CallAccess l msg dst base a)

#print axioms call_frame
#print axioms call_stack

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
