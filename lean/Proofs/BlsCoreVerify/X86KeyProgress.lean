import Proofs.BlsCoreVerify.X86KeyBranch
import Proofs.BlsCoreVerify.X86Progress

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


def keyNext (ok : Bool) : Nat := if ok then 111 else 433

theorem Progress.keyRoute (ok : Bool) (h : Progress l msg base a s (Wrapper.Key.statusOffset))
    (status : s.regs.get .rax = (if ok then 0#64 else 5#64))
    (r : Wrapper.Key.Routed s t) :
    Routed l msg base a s t (keyNext ok) := by
  have mem : memory t = memory s := by unfold memory;rw [r.memory]
  refine ⟨⟨?_,?_,by rw [mem];exact h.trail⟩,mem⟩
  · constructor
    all_goals first | exact r.live | rw [r.registers]
    all_goals first | exact h.regs.stack | exact h.regs.key | exact h.regs.message |
      exact h.regs.signature | exact h.regs.work | exact h.regs.output
  · rw [r.pc,h.pc,status,BitVec.add_assoc]
    cases ok <;> rfl

theorem key_route_paired (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b) (ok : Bool)
    (x : Progress l msg base a s (Wrapper.Key.statusOffset))
    (y : Progress l msg base b t (Wrapper.Key.statusOffset))
    (left : s.regs.get .rax = (if ok then 0#64 else 5#64)) (rightCode : t.regs.get .rax = (if ok then 0#64 else 5#64)) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth s log u ∧ LinkedReplay (profileWrapperFamily fast base) right t log v ∧
      Routed l msg base a s u (keyNext ok) ∧ Routed l msg base b t v (keyNext ok) := by
  obtain ⟨log,lft,rgt,a1,b1,n⟩ := Wrapper.Key.status_paired fast s t x.pc y.pc
    x.regs.live y.regs.live (p.image _ (x.effect p)) (q.image _ (y.effect q)) p.code q.code p.failed
  exact ⟨log,_,_,n.le,lft,rgt,x.keyRoute ok left a1,y.keyRoute ok rightCode b1⟩

#print axioms Progress.keyRoute
#print axioms key_route_paired

end Crypto.BlsCoreVerify.X86_64.Stages
