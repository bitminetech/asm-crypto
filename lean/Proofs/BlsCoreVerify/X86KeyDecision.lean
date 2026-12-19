import Proofs.BlsCoreVerify.X86KeyProgress
import Proofs.BlsCoreVerify.X86NegSite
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

theorem arrive_key (p : Entry l msg dst base fast auth a) (h : Progress l msg base a s CallSite.validate.start)
    (ok : Checked l (wire l (memory a)) (memory s)) :
    Arrived l msg fast base a (entered fast .validate s) .validate ∧ Checked l (wire l (memory a)) (memory (entered fast .validate s)) := by
  obtain ⟨landed,work,out⟩ := h.arrive p .validate
  have layout := p.inputs.space.layout
  exact ⟨landed,ok.keep layout (work.sub (layout.inside .signature)) out⟩

def keyAccepted (l : Layout) (a : Cpu) :=
  (BlsKeyValidatePoint.reference (publicKey l (memory a))).isSome

structure KeyDecision (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  progress : Progress l msg base a s Wrapper.Key.statusOffset
  code : s.regs.get .rax = if keyAccepted l a then 0#64 else 5#64
  bad : s.regs.get .rax ≠ 0 → Result l (publicKey l (memory a)) (wire l (memory a)) (memory s)
  good : s.regs.get .rax = 0 → KeyReady l (publicKey l (memory a)) (wire l (memory a)) (memory s)

theorem Arrived.judge (p : Entry l msg dst base fast auth a) (h : Arrived l msg fast base a s .validate)
    (ok : Checked l (wire l (memory a)) (memory s))
    (r : ReturnedTo s t) (f : Child (stack a) 2504 (stagedKey l) (memory s) (memory t))
    (status : t.regs.get .rax = BlsKeyValidatePoint.status (publicKey l (memory a)))
    (out : ∀ pt, BlsKeyValidatePoint.reference (publicKey l (memory a)) = some pt →
      BlsG1Double.readPoint (memory t) l.q = pt) :
    KeyDecision l msg base a t := by
  obtain ⟨back,pc⟩ := h.landing.resume r
  obtain ⟨trail,bad,good⟩ := key_decision p.inputs.space (by change 16 ≤ 72;decide) f ok status out
  exact ⟨⟨back,pc,h.trail.trans trail⟩,status,bad,good⟩

def AfterKey (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) (ok : Bool) :=
  if ok then ValidatedKey l msg base a s else AtExit l msg base a s

theorem KeyDecision.after {ok : Bool} (h : KeyDecision l msg base a s)
    (code : s.regs.get .rax = if ok then 0#64 else 5#64)
    (r : Routed l msg base a s t (keyNext ok)) : AfterKey l msg base a t ok := by
  cases ok
  · refine ⟨r.toProgress,?_⟩
    rw [r.same]
    exact h.bad (by rw [code];decide)
  · have passed : KeyReady l (publicKey l (memory a)) (wire l (memory a)) (memory t) := by
      rw [r.same]
      exact h.good code
    exact ⟨r.toProgress,passed.toChecked,passed.accepted,passed.key⟩

theorem key_routes (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (x : KeyDecision l msg base a s) (y : KeyDecision l msg base b t)
    (key : publicKey l (memory a) = publicKey l (memory b)) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth s log u ∧ LinkedReplay (profileWrapperFamily fast base) right t log v ∧
      AfterKey l msg base a u (keyAccepted l a) ∧ AfterKey l msg base b v (keyAccepted l a) := by
  have eq : keyAccepted l a = keyAccepted l b := by unfold keyAccepted;rw [key]
  have z := y.code
  rw [← eq] at z
  obtain ⟨e,u,v,n,i,j,r,w⟩ := key_route_paired p q _ x.progress y.progress x.code z
  exact ⟨e,u,v,n,i,j,x.after x.code r,y.after z w⟩

#print axioms arrive_key
#print axioms Arrived.judge
#print axioms KeyDecision.after
#print axioms key_routes

end Crypto.BlsCoreVerify.X86_64.Stages
