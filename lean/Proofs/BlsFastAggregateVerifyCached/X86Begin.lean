import Proofs.BlsFastAggregateVerifyCached.X86Entry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open Wrapper (captureEvents headerRows)
open Crypto.BlsXmd.X86_64 (record)

theorem Entry.preflight (p : Entry l msg dst base fast auth a) :
    LinkedReplay (profileWrapperFamily fast base) auth a (captureEvents base (a.regs.get .rsp) ++
      record (start a).rip gate (headerRows (start a))) (checked a) := by
  have first : LinkedReplay (profileWrapperFamily fast base) auth a
      (captureEvents base (a.regs.get .rsp)) (start a) := by
    unfold start
    exact Wrapper.capture_linked p.regs.pc p.regs.live (p.image a ⟨.refl _,fun _ _ _ _ _ => rfl⟩) p.code
      (Wrapper.capture_grants _ _ p.regs.live p.save)
  unfold checked
  exact first.append (Wrapper.header_linked p.at_gate p.capture.live (p.image _ (p.effect.effect l))
    p.code p.header (by rw [p.at_gate,BitVec.add_assoc];exact p.failed))

theorem Entry.begin_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (sp : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e : List Event, e.length = 11 ∧ LinkedReplay (profileWrapperFamily fast base) auth a e (checked a) ∧
      LinkedReplay (profileWrapperFamily fast base) right b e (checked b) := by
  have eq : headerRows (start a) = headerRows (start b) := by
    rw [headerRows,headerRows,p.capture.message,q.capture.message,p.regs.message,q.regs.message,
      p.capture.work,q.capture.work,p.regs.work,q.regs.work]
  refine ⟨_,?_,p.preflight,?_⟩
  · rw [List.length_append]
    rfl
  · rw [eq,sp,p.at_gate,← q.at_gate]
    exact q.preflight

#print axioms Entry.preflight
#print axioms Entry.begin_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
