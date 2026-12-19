import Proofs.BlsEthFastAggregateVerify.RISCVScreen

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked screen

def launch (base : Addr) (a : CPU) := entered .core base (screen a)

theorem Entry.prefix (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.verifies) (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e : List (List Access), e.length = 23 ∧
      Replay base a e (launch base a) ∧ Replay base b e (launch base b) := by
  obtain ⟨_,len,r,t⟩ := p.screen_pair q fit.1 sp
  have x := p.frame_screen.effect l
  have y := q.frame_screen.effect l
  obtain ⟨_,n,h,g⟩ := invoke_paired .core _ _ (p.worker_pc fit) (q.worker_pc fit)
    (p.image _ x) (q.image _ y) (p.code _ x) (q.code _ y)
  exact ⟨_,by rw [List.length_append,len,n],r.append h,t.append g⟩

#print axioms Entry.prefix

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
