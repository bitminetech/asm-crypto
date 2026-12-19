import Proofs.BlsCoreVerify.RISCVKeyBranch
import Proofs.BlsCoreVerify.RISCVProgress

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


def keyNext (ok : Bool) : Nat := if ok then 82 else 206

theorem Progress.keyRoute (ok : Bool) (h : Progress l msg base a s (Wrapper.Key.statusOffset))
    (status : s.reg 10#5 = (if ok then 0#64 else 5#64))
    (r : Wrapper.Key.StatusRouted s t) :
    Routed l msg base a s t (keyNext ok) := by
  have mem : memory t = memory s := by unfold memory;rw [r.memory]
  refine ⟨⟨?_,?_,by rw [mem];exact h.trail⟩,mem⟩
  · constructor <;> rw [r.regs]
    all_goals first | exact h.regs.stack | exact h.regs.key | exact h.regs.message |
      exact h.regs.signature | exact h.regs.work | exact h.regs.output
  · rw [r.pc,h.pc,status,BitVec.add_assoc]
    cases ok <;> rfl

theorem key_route_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b) (ok : Bool)
    (x : Progress l msg base a s (Wrapper.Key.statusOffset))
    (y : Progress l msg base b t (Wrapper.Key.statusOffset))
    (left : s.reg 10#5 = (if ok then 0#64 else 5#64)) (rightCode : t.reg 10#5 = (if ok then 0#64 else 5#64)) :
    ∃ log u v, List.length log ≤ 2 ∧ Replay base s log u ∧ Replay base t log v ∧
      Routed l msg base a s u (keyNext ok) ∧ Routed l msg base b t v (keyNext ok) := by
  have lft := Wrapper.Key.status_replay s x.pc (p.image _ (x.effect p)) (p.code _ (x.effect p))
  have rgt := Wrapper.Key.status_replay t y.pc (q.image _ (y.effect q)) (q.code _ (y.effect q))
  exact ⟨_,_,_,by change 1 ≤ 2;decide,lft,rgt,x.keyRoute ok left (Wrapper.Key.route_status _),
    y.keyRoute ok rightCode (Wrapper.Key.route_status _)⟩

#print axioms Progress.keyRoute
#print axioms key_route_paired

end Crypto.BlsCoreVerify.RISCV64.Stages
