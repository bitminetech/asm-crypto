import Proofs.BlsSign.X86Materials
import Proofs.BlsSign.X86WorkerLink
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)

open Crypto.X86_64.Linked (Family)
open Crypto.X86_64 (platformState)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)

def parserFamily (fast : Bool) (base : Val) : Family Unit :=
  { wrapperFamily (parserBase fast base) with bytes := fun _ => BlsSecretKey.X86_64.instructions, decoder := fun _ => BlsSecretKey.X86_64.decodeChunk }

theorem Native.linked {e : List Event} (h : Native fast base auth s e t) :
    ∃ r, Within r auth ∧ LinkedReplay (parserFamily fast base) r s e t := by
  obtain ⟨r,sub,path⟩ := h
  refine ⟨r,sub,?_⟩
  generalize BlsSecretKey.X86_64.path _ = ops at path
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := parserFamily fast base) (r := ()) live fetched (.localInstruction form) observed grants ih

theorem Prefix.platform {e : List Event} (h : Prefix base fast auth s e t) :
    platformState t = platformState s := by
  cases h with
  | run i j =>
    obtain ⟨_,_,path⟩ := j.linked
    exact path.keeps_platform.trans i.keeps_platform

theorem Choice.platform {e : List Event} (h : Choice base fast auth s e t) :
    platformState t = platformState s := by
  cases h with
  | run i j => exact j.keeps_platform.trans i.platform

theorem Decided.to_worker (p : Entry l msg dst base fast auth a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) (target : canonical (CallSite.point.target fast base) = true) :
    Entered fast base .point (afterGate s) (entered fast .point (afterGate s)) :=
  entered_effect .point (h.next_pc p ok fits) h.frame.gate.live target

theorem Decided.request_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (stack : a.regs.get .rsp = b.regs.get .rsp) (pa : Push ra a) (pb : Push rb b) :
    ∃ e, List.length e ≤ 13 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (entered fast .point (afterGate s)) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e (entered fast .point (afterGate t)) := by
  obtain ⟨e,len,left,right⟩ := h.gate_pair p q k ok ok' stack
  have ps := h.next_pc p ok fits
  have pt := k.next_pc q ok' fits
  have v := h.frame.gate
  have w := k.frame.gate
  have same : (afterGate s).regs.get .rsp = (afterGate t).regs.get .rsp :=
    v.stack.trans ((congrArg (· - 88#64) stack).trans w.stack.symm)
  obtain ⟨f,i,j,n⟩ := invoke_paired .point ps pt v.live w.live same
    (p.image _ v.view) (q.image _ w.view) p.code q.code
    ((pa.at_stack v.stack).invoke _ ps v.live p.code) ((pb.at_stack w.stack).invoke _ pt w.live q.code)
  exact ⟨_,by rw [List.length_append];omega,left.append i,right.append j⟩

#print axioms Native.linked
#print axioms Prefix.platform
#print axioms Choice.platform
#print axioms Decided.to_worker
#print axioms Decided.request_pair

end Crypto.BlsSign.X86_64.Stages
