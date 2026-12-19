import Proofs.BlsCoreVerifyPoint.RISCVParseResult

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


structure Progress (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) (off : Nat) : Prop where
  regs : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

variable {off : Nat}

theorem Progress.effect (h : Progress l msg base a s off) (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory s) := p.effect.trans h.trail.toEffect

def next (second ok : Bool) : Nat := if ok then (if second then 132 else 54) else 220

structure Routed (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s t : CPU)
    (off : Nat) : Prop extends Progress l msg base a t off where
  same : memory t = memory s

theorem Decoded.progress (h : Decoded l msg base a s) :
    Progress l msg base a s (Wrapper.statusOffset false) := ⟨h.active,h.pc,h.trail⟩

theorem Progress.route (second ok : Bool) (h : Progress l msg base a s (Wrapper.statusOffset second))
    (status : s.reg 10#5 = (if ok then 0#64 else 10#64))
    (r : Wrapper.StatusRouted second s t) :
    Routed l msg base a s t (next second ok) := by
  have mem : memory t = memory s := by unfold memory;rw [r.memory]
  refine ⟨⟨?_,?_,by rw [mem];exact h.trail⟩,mem⟩
  · constructor <;> rw [r.regs]
    all_goals first | exact h.regs.stack | exact h.regs.key | exact h.regs.message |
      exact h.regs.signature | exact h.regs.work | exact h.regs.output
  · rw [r.pc,h.pc,status,BitVec.add_assoc]
    cases second <;> cases ok <;> rfl

theorem route_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b) (second ok : Bool)
    (x : Progress l msg base a s (Wrapper.statusOffset second))
    (y : Progress l msg base b t (Wrapper.statusOffset second))
    (left : s.reg 10#5 = (if ok then 0#64 else 10#64)) (rightCode : t.reg 10#5 = (if ok then 0#64 else 10#64)) :
    ∃ log u v, List.length log ≤ 2 ∧ Replay base s log u ∧ Replay base t log v ∧
      Routed l msg base a s u (next second ok) ∧ Routed l msg base b t v (next second ok) := by
  have lft := Wrapper.status_replay second s x.pc (p.image _ (x.effect p)) (p.code _ (x.effect p))
  have rgt := Wrapper.status_replay second t y.pc (q.image _ (y.effect q)) (q.code _ (y.effect q))
  exact ⟨_,_,_,by change 1 ≤ 2;decide,lft,rgt,x.route second ok left (Wrapper.route_status _ _),
    y.route second ok rightCode (Wrapper.route_status _ _)⟩

#print axioms Progress.effect
#print axioms Decoded.progress
#print axioms Progress.route
#print axioms route_paired

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
