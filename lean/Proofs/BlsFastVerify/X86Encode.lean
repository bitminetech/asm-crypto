import Proofs.BlsFastVerify.X86SumRun
import Proofs.BlsSkToPk.X86Compress
import Proofs.BlsSkToPk.X86ADXCompress

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
variable {auth right : Authority}

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

theorem ToEncode.same (h : ToEncode l msg base fast a s t)
    (j : ToEncode l msg base fast b u w) (sp : stack a = stack b) : BlsG1Compress.X86_64.SamePublic t w := by
  have x := h.sent.landed
  have y := j.sent.landed
  rw [← sp] at y
  obtain ⟨i,o⟩ := x.actual
  obtain ⟨i',o'⟩ := y.actual
  exact ⟨x.sp.trans y.sp.symm,i.trans i'.symm,o.trans o'.symm,x.link.trans y.link.symm⟩

theorem ToEncode.sameADX (h : ToEncode l msg base fast a s t)
    (j : ToEncode l msg base fast b u w) (sp : stack a = stack b) : BlsG1Compress.X86_64.ADX.SamePublic t w := by
  have x := h.sent.landed
  have y := j.sent.landed
  rw [← sp] at y
  obtain ⟨i,o⟩ := x.actual
  obtain ⟨i',o'⟩ := y.actual
  exact ⟨x.sp.trans y.sp.symm,i.trans i'.symm,o.trans o'.symm,x.link.trans y.link.symm⟩

open Crypto.BlsSkToPk.X86_64 (widen)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)

def encodeLimit : Bool → Nat
  | false => BlsG1Compress.X86_64.instructionBound
  | true => BlsG1Compress.X86_64.ADX.instructionBound

def EncodeTrace (base : Val) (fast : Bool) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  match fast with
  | false => LinkedReplay (BlsG1Compress.X86_64.linked (CallSite.compress.target fast base) (BlsG1Compress.X86_64.affineEntry s)) auth s e t
  | true => LinkedReplay (BlsG1Compress.X86_64.ADX.linked (CallSite.compress.target fast base) (BlsG1Compress.X86_64.ADX.affineEntry s)) auth s e t

def EncodeSite (base : Val) (fast : Bool) (auth : Authority) (s : Cpu) : Prop :=
  match fast with
  | false => BlsG1Compress.X86_64.FastVerifySite (CallSite.compress.target fast base) auth s
  | true => BlsG1Compress.X86_64.ADX.FastVerifySite (CallSite.compress.target fast base) auth s

theorem ToEncode.run_pair (h : ToEncode l msg base fast a s t)
    (j : ToEncode l msg base fast b u w)
    (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (left : EncodeSite base fast auth t) (other : EncodeSite base fast auth w)
    (sp : stack a = stack b) :
    ∃ e x y, List.length e ≤ encodeLimit fast ∧
      EncodeTrace base fast auth t e x ∧ EncodeTrace base fast auth w e y ∧
      AtCore l msg base a x ∧ AtCore l msg base b y := by
  cases fast
  · obtain ⟨x,y,e,n,a1,b1,r,t1⟩ := BlsG1Compress.X86_64.completed_pair
      (BlsG1Compress.X86_64.clip (h.caller p left)) (BlsG1Compress.X86_64.clip (j.caller q other)) (h.same j sp)
    refine ⟨e,x,y,n,widen a1 (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
      widen b1 (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
      h.next p (h.sent.landed.written r)
        (h.sent.landed.compression_frame (byte_retained _ _) ?_) (h.sent.landed.compressed r),
      j.next q (j.sent.landed.written t1)
        (j.sent.landed.compression_frame (byte_retained _ _) ?_) (j.sent.landed.compressed t1)⟩
    · exact fun z nf no => byteView_cells (a1.keeps_unwritable z (fun g => g.2.elim no nf))
    · exact fun z nf no => byteView_cells (b1.keeps_unwritable z (fun g => g.2.elim no nf))
  · obtain ⟨x,y,e,n,a1,b1,r,t1⟩ := BlsG1Compress.X86_64.ADX.completed_pair
      (BlsG1Compress.X86_64.ADX.clip (h.callerADX p left)) (BlsG1Compress.X86_64.ADX.clip (j.callerADX q other)) (h.sameADX j sp)
    refine ⟨e,x,y,n,widen a1 (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
      widen b1 (fun _ z => z.1) (fun _ z => z.1) (fun _ z => z.1),
      h.next p (h.sent.landed.writtenADX r)
        (h.sent.landed.compression_frame (byte_retained _ _) ?_) (h.sent.landed.compressedADX r),
      j.next q (j.sent.landed.writtenADX t1)
        (j.sent.landed.compression_frame (byte_retained _ _) ?_) (j.sent.landed.compressedADX t1)⟩
    · exact fun z nf no => byteView_cells (a1.keeps_unwritable z (fun g => g.2.elim no nf))
    · exact fun z nf no => byteView_cells (b1.keeps_unwritable z (fun g => g.2.elim no nf))

#print axioms ToEncode.same
#print axioms ToEncode.sameADX
#print axioms ToEncode.run_pair

end Crypto.BlsFastVerify.X86_64.Stages
