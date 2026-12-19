import Proofs.BlsCoreVerifyPoint.X86ParseResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


structure Progress (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) (off : Nat) : Prop where
  regs : Active l msg (stack a) s
  pc : s.rip = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

variable {off : Nat}

theorem Progress.effect (h : Progress l msg base a s off) (p : Entry l msg dst base fast auth a) :
    Effect l (stack a) (memory a) (memory s) := p.effect.trans h.trail.toEffect

def next (second ok : Bool) : Nat := if ok then (if second then 406 else 60) else 671

structure Routed (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s t : Cpu)
    (off : Nat) : Prop extends Progress l msg base a t off where
  same : memory t = memory s

theorem Decoded.progress (h : Decoded l msg base a s) :
    Progress l msg base a s (Wrapper.statusOffset false) := ⟨h.active,h.pc,h.trail⟩

theorem Progress.route (second ok : Bool) (h : Progress l msg base a s (Wrapper.statusOffset second))
    (status : s.regs.get .rax = (if ok then 0#64 else 10#64))
    (r : Wrapper.Routed second s t) :
    Routed l msg base a s t (next second ok) := by
  have mem : memory t = memory s := by unfold memory;rw [r.memory]
  refine ⟨⟨?_,?_,by rw [mem];exact h.trail⟩,mem⟩
  · constructor
    all_goals first | exact r.live | rw [r.registers]
    all_goals first | exact h.regs.stack | exact h.regs.key | exact h.regs.message |
      exact h.regs.signature | exact h.regs.work | exact h.regs.output
  · rw [r.pc,h.pc,status,BitVec.add_assoc]
    cases second <;> cases ok <;> rfl

theorem route_paired (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b) (second ok : Bool)
    (x : Progress l msg base a s (Wrapper.statusOffset second))
    (y : Progress l msg base b t (Wrapper.statusOffset second))
    (left : s.regs.get .rax = (if ok then 0#64 else 10#64)) (rightCode : t.regs.get .rax = (if ok then 0#64 else 10#64)) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth s log u ∧ LinkedReplay (profileWrapperFamily fast base) right t log v ∧
      Routed l msg base a s u (next second ok) ∧ Routed l msg base b t v (next second ok) := by
  obtain ⟨log,lft,rgt,a1,b1,n⟩ := Wrapper.status_paired fast second s t x.pc y.pc
    x.regs.live y.regs.live (p.image _ (x.effect p)) (q.image _ (y.effect q)) p.code q.code p.failed
  exact ⟨log,_,_,n.le,lft,rgt,x.route second ok left a1,y.route second ok rightCode b1⟩

#print axioms Progress.effect
#print axioms Decoded.progress
#print axioms Progress.route
#print axioms route_paired

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
