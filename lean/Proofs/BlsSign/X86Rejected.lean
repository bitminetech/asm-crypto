import Proofs.BlsSign.X86Resume

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.BlsSkToPk (accepted)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open EthLib.Cryptography.Bls (BlsError)
variable {err : BlsError}


def routed (s : Cpu) := execute (rootCheck true) s
def failedRun (s : Cpu) := execute finish (routed s)

theorem Routed.leave {second : Bool} (e : Routed second s t) (x : Exit a s) : Exit a t := by
  refine ⟨x.valid,?_,?_,e.live,?_,x.target⟩
  · rw [e.registers,x.stack]
  · rw [e.memory];exact x.saved
  · rw [e.memory];exact x.link

theorem Routed.view {second : Bool} (e : Routed second s t) (x : View l a s) : View l a t := by
  constructor <;> rw [e.memory]
  · exact x.access
  · exact x.fixed

theorem Resumed.failure (h : Resumed l base a s) (p : Entry l msg dst base fast ra a)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .error err)
    (e : Routed true s (routed s)) :
    (routed s).rip = base + 134#64 ∧ Outcome l a (failedRun s) := by
  obtain ⟨_,valid,_⟩ := accepted_scalar ok
  have code := worker_error h.answer bad
  refine ⟨?_,(e.leave h.exit).outcome ?_⟩
  · rw [e.pc,h.pc,code,BitVec.add_assoc];rfl
  · unfold Output
    rw [e.memory,e.registers]
    exact Answer.worker_failure p.inputs.room fits valid h.effect h.answer (by rw [code];decide)

theorem failure_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .error err)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (target : canonical (base+134#64) = true)
    (x : Resumed l base a s) (y : Resumed l base b t) :
    ∃ e, List.length e = 10 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (failedRun s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e (failedRun t) ∧
      Outcome l a (failedRun s) ∧ Outcome l b (failedRun t) := by
  obtain ⟨e,l₁,l₂,u,v,n⟩ := status_paired fast true s t x.pc y.pc
    x.exit.live y.exit.live (p.image _ x.view) (q.image _ y.view) p.code q.code target
  obtain ⟨ps,i⟩ := x.failure p ok fits bad u
  obtain ⟨pt,j⟩ := y.failure q ok' fits bad v
  have xs := u.leave x.exit
  have xt := v.leave y.exit
  obtain ⟨f,r₁,r₂,m⟩ := Wrapper.profile_return_paired .ok fast (base := base) _ _ ps pt
    (p.image _ (u.view x.view)) (q.image _ (v.view y.view)) p.code q.code
    xs.live xt.live xs.canonical xt.canonical (by rw [routed,routed,xs.stack,xt.stack,stack])
    (p.grants xs) (q.grants xt)
  exact ⟨e++f,by rw [List.length_append,n,m],l₁.append r₁,l₂.append r₂,i,j⟩

#print axioms Routed.leave
#print axioms Routed.view
#print axioms Resumed.failure
#print axioms failure_pair

end Crypto.BlsSign.X86_64.Stages
