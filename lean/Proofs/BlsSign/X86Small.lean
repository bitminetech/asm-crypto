import Proofs.BlsSign.X86HeaderPair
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

theorem Decided.small_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (small : ¬l.fits) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ u v e, List.length e ≤ 22 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e u ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e v ∧ Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,len,left,right⟩ := h.gate_pair p q k ok ok' stack
  have ps := h.small_pc p ok small
  have pt := k.small_pc q ok' small
  obtain ⟨x,z⟩ := h.short p ok small
  obtain ⟨y,r⟩ := k.short q ok' small
  have v := h.frame.gate
  have w := k.frame.gate
  have same : (afterGate s).regs.get .rsp = (afterGate t).regs.get .rsp :=
    v.stack.trans ((congrArg (· - 88#64) stack).trans w.stack.symm)
  obtain ⟨f,n,i,j⟩ := report_return .short ps pt same (p.image _ v.view) (q.image _ w.view)
    p.code q.code x y (p.grants x) (q.grants y)
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,x.outcome z,y.outcome r⟩

#print axioms Decided.small_pair

end Crypto.BlsSign.X86_64.Stages
