import Proofs.BlsSign.X86CompressNative
import Proofs.BlsSign.X86EncEntry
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

def EncInstalled (fast : Bool) (base : Address) (auth : Authority) (s : Cpu) : Prop :=
  if fast then ∃ c : BlsG2Compress.X86_64.ADX.Caller base, c.cpu = s ∧ c.authority = auth
  else ∃ c : BlsG2Compress.X86_64.Caller base, c.cpu = s ∧ c.authority = auth

inductive EncRun : Bool → Address → Authority → Cpu → List Event → Cpu → Prop where
  | regular {base auth events t} (c : BlsG2Compress.X86_64.Caller base)
      (rights : c.authority = auth) (path : Base.CompressRun c events t) :
      EncRun false base auth c.cpu events t
  | adx {base auth events t} (c : BlsG2Compress.X86_64.ADX.Caller base)
      (rights : c.authority = auth) (path : Fast.CompressRun c events t) :
      EncRun true base auth c.cpu events t

theorem EncRun.effect {e : List Event} (h : EncRun fast base auth s e t) : CompressEffect s t := by
  cases h with
  | regular _ _ path => exact path.effect
  | adx _ _ path => exact path.effect

def compressBound := max BlsG2Compress.X86_64.instructionBound BlsG2Compress.X86_64.ADX.instructionBound

theorem EncArgs.paired (x : EncArgs l base fast a s) (y : EncArgs l base fast b t)
    (i : EncInstalled fast (compressBase fast base) ra s) (j : EncInstalled fast (compressBase fast base) rb t)
    (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ u v e, List.length e ≤ compressBound ∧ EncRun fast (compressBase fast base) ra s e u ∧
      EncRun fast (compressBase fast base) rb t e v := by
  have same := x.stack.trans ((congrArg (fun r => savedAt r 96) stack).trans y.stack.symm)
  have src := x.input.trans y.input.symm
  have dst := x.output.trans y.output.symm
  have link := x.link.trans y.link.symm
  cases fast with
  | false =>
    obtain ⟨c,rfl,rc⟩ := i
    obtain ⟨d,rfl,rd⟩ := j
    obtain ⟨u,v,e,len,p,q⟩ := Base.compress_pair c d ⟨same,src,dst,link⟩
    exact ⟨u,v,e,len.trans (Nat.le_max_left _ _),.regular c rc p,.regular d rd q⟩
  | true =>
    obtain ⟨c,rfl,rc⟩ := i
    obtain ⟨d,rfl,rd⟩ := j
    obtain ⟨u,v,e,len,p,q⟩ := Fast.compress_pair c d ⟨same,src,dst,link⟩
    exact ⟨u,v,e,len.trans (Nat.le_max_right _ _),.adx c rc p,.adx d rd q⟩

#print axioms EncRun.effect
#print axioms EncArgs.paired

end Crypto.BlsSign.X86_64.Stages
