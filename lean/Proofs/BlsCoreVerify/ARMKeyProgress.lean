import Proofs.BlsCoreVerify.ARMKeyBranch
import Proofs.BlsCoreVerify.ARMProgress

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}


def keyNext (ok : Bool) : Nat := if ok then 108 else 264

theorem Progress.keyRoute (p : Entry l msg dst base a) (ok : Bool)
    (h : Progress l msg base a s (Wrapper.Key.statusOffset))
    (status : s.readReg64 .x0 = if ok then 0#64 else 5#64) :
    let u := s.setPC (base + BitVec.ofNat 64 (keyNext ok))
    LinkedExecution (imageAt base) s (Wrapper.Key.branchEvents base (stack a).body ok) u ∧
      Routed l msg base a s u (keyNext ok) := by
  have code : Wrapper.Key.failureCode = 5#64 := by rfl
  have step := Wrapper.Key.status_replay ok s h.pc (by rw [code];exact status) (p.image _ (h.effect p)) h.regs.live
  rw [h.regs.stack, show Wrapper.Key.nextOffset ok = keyNext ok by cases ok <;> rfl] at step
  obtain ⟨sp,key,m,sig,w,v,live⟩ := h.regs
  exact ⟨step,⟨⟨⟨sp,key,m,sig,w,v,live⟩,rfl,h.trail⟩,rfl⟩⟩

theorem key_route_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b) (ok : Bool)
    (x : Progress l msg base a s (Wrapper.Key.statusOffset))
    (y : Progress l msg base b t (Wrapper.Key.statusOffset))
    (left : s.readReg64 .x0 = (if ok then 0#64 else 5#64)) (rightCode : t.readReg64 .x0 = (if ok then 0#64 else 5#64)) (equalStack : a.sp = b.sp) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedExecution (imageAt base) s log u ∧ LinkedExecution (imageAt base) t log v ∧
      Routed l msg base a s u (keyNext ok) ∧ Routed l msg base b t v (keyNext ok) := by
  obtain ⟨lft,a1⟩ := x.keyRoute p ok left
  obtain ⟨rgt,b1⟩ := y.keyRoute q ok rightCode
  have eq : stack a = stack b := by unfold stack;rw [equalStack]
  rw [eq] at lft
  exact ⟨_,_,_,by change 1 ≤ 2;decide,lft,rgt,a1,b1⟩

#print axioms Progress.keyRoute
#print axioms key_route_paired

end Crypto.BlsCoreVerify.ARM64.Stages
