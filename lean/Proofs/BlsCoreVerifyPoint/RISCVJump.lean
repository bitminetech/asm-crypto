import Proofs.BlsCoreVerifyPoint.RISCVParseRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

structure Arrived (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s : CPU) (site : CallSite) : Prop where
  landing : Landing l msg (stack a) base site s
  trail : Trail l (stack a) (memory (start a)) (memory s)

theorem Progress.arrive (_p : Entry l msg dst base a) (site : CallSite)
    (h : Progress l msg base a s site.start) :
    Arrived l msg base a (entered site base s) site ∧
      Unchanged (memory s) (memory (entered site base s)) l.work ∧
      Unchanged (memory s) (memory (entered site base s)) l.out := by
  refine ⟨⟨h.regs.invoke site h.pc,?_⟩,?_⟩
  · rw [invocation_memory base site s]
    exact h.trail
  · rw [invocation_memory base site s]
    exact ⟨.refl _ _,.refl _ _⟩

theorem Progress.jump_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (site : CallSite) (h : Progress l msg base a s site.start)
    (j : Progress l msg base b t site.start) (_same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e : List (List Access), e.length ≤ 7 ∧ Replay base s e (entered site base s) ∧
      Replay base t e (entered site base t) := by
  exact invoke_paired site _ _ h.pc j.pc (p.image _ (h.effect p)) (q.image _ (j.effect q))
    (p.code _ (h.effect p)) (q.code _ (j.effect q))

#print axioms Progress.arrive
#print axioms Progress.jump_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
