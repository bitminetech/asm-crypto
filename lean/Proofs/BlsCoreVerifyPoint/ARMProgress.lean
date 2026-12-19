import Proofs.BlsCoreVerifyPoint.ARMParseResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}


structure Progress (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) (off : Nat) : Prop where
  regs : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

variable {off : Nat}

theorem Progress.effect (h : Progress l msg base a s off) (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory s) := p.effect.trans h.trail.toEffect

def next (second ok : Bool) : Nat := if ok then (if second then 208 else 72) else 328

structure Routed (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s t : State)
    (off : Nat) : Prop extends Progress l msg base a t off where
  same : memory t = memory s

theorem Decoded.progress (h : Decoded l msg base a s) :
    Progress l msg base a s (Wrapper.statusOffset false) := ⟨h.active,h.pc,h.trail⟩

theorem Progress.route (p : Entry l msg dst base a) (second ok : Bool)
    (h : Progress l msg base a s (Wrapper.statusOffset second))
    (status : s.readReg64 .x0 = if ok then 0#64 else 10#64) :
    let u := s.setPC (base + BitVec.ofNat 64 (next second ok))
    LinkedExecution (imageAt base) s (Wrapper.branchEvents base (stack a).body second ok) u ∧
      Routed l msg base a s u (next second ok) := by
  have code : Wrapper.failureCode second = 10#64 := by cases second <;> rfl
  have step := Wrapper.status_replay second ok s h.pc (by rw [code];exact status) (p.image _ (h.effect p)) h.regs.live
  rw [h.regs.stack, show Wrapper.nextOffset second ok = next second ok by cases second <;> cases ok <;> rfl] at step
  obtain ⟨sp,key,m,sig,w,v,live⟩ := h.regs
  exact ⟨step,⟨⟨⟨sp,key,m,sig,w,v,live⟩,rfl,h.trail⟩,rfl⟩⟩

theorem route_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b) (second ok : Bool)
    (x : Progress l msg base a s (Wrapper.statusOffset second))
    (y : Progress l msg base b t (Wrapper.statusOffset second))
    (left : s.readReg64 .x0 = (if ok then 0#64 else 10#64)) (rightCode : t.readReg64 .x0 = (if ok then 0#64 else 10#64)) (equalStack : a.sp = b.sp) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedExecution (imageAt base) s log u ∧ LinkedExecution (imageAt base) t log v ∧
      Routed l msg base a s u (next second ok) ∧ Routed l msg base b t v (next second ok) := by
  obtain ⟨lft,a1⟩ := x.route p second ok left
  obtain ⟨rgt,b1⟩ := y.route q second ok rightCode
  have eq : stack a = stack b := by unfold stack;rw [equalStack]
  rw [eq] at lft
  exact ⟨_,_,_,by change 1 ≤ 2;decide,lft,rgt,a1,b1⟩

#print axioms Progress.effect
#print axioms Decoded.progress
#print axioms Progress.route
#print axioms route_paired

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
