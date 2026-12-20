import Proofs.BlsFastAggregateVerifyCached.RISCVStart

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


variable (h : Launch l msg dst base a) (q : Launch l msg dst base b)
  (sp : a.reg 2#5 = b.reg 2#5) (fit : l.fits) (more : l.table.indices ≠ [])

include h q sp fit more

theorem Launch.paired :
    ∃ e, List.length e = 138 ∧ Replay base a e (seeded a) ∧
      Replay base b e (seeded b) := by
  have st : (stack a).body = (stack b).body := by simp only [Stack.body,stack,sp]
  have same := h.stack_eq.trans (st.trans q.stack_eq.symm)
  obtain ⟨e,len,u,v⟩ := h.toListing.prefix q.toListing sp fit

  have eq := setup_public base (initial a) (initial b) (h.position fit more)
    (q.position fit more) same h.room
  refine ⟨_,?_,u.append (h.init_path fit more),v.append ?_⟩
  · rw [List.length_append,len,setup_length]
  · rw [eq];exact q.init_path fit more

#print axioms Launch.paired

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
