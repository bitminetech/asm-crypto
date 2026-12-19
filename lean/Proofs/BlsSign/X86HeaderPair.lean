import Proofs.BlsSign.X86Invalid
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

theorem Decided.gate_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (_stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 6 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (afterGate s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e (afterGate t) := by
  have ps := h.at_gate ok
  have pt := k.at_gate ok'
  have v := h.frame
  have w := k.frame
  have i := Wrapper.header_linked ps v.live (p.image _ v.view) p.code (v.header p)
    (by rw [ps,BitVec.add_assoc];exact p.reject)
  have j := Wrapper.header_linked pt w.live (q.image _ w.view) q.code (w.header q)
    (by rw [pt,BitVec.add_assoc];exact q.reject)
  have eq : Wrapper.headerRows s = Wrapper.headerRows t := by
    rw [Wrapper.headerRows,Wrapper.headerRows,v.message,w.message,v.work,w.work]
  rw [eq,ps] at i
  rw [pt] at j
  exact ⟨_,by change 4 ≤ 6;decide,i,j⟩

#print axioms Decided.gate_pair

end Crypto.BlsSign.X86_64.Stages
