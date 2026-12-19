import Proofs.BlsSign.X86EncEntry
import Proofs.BlsSign.X86Small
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

structure Signed (l : Layout) (base : Address) (a s : Cpu) : Prop where
  exit : Exit a s
  pc : s.rip = base + BitVec.ofNat 64 (Wrapper.reportOffset .ok)
  answer : Answer l (inputKey l a) (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem) 0#64

theorem Signed.view (h : Signed l base a s) : View l a s :=
  ⟨h.answer.access,h.answer.frame⟩

theorem Signed.reported (h : Signed l base a s) :
    Exit a (report .ok s) ∧ Output l a (report .ok s) := by
  have x := h.exit
  constructor
  · refine ⟨x.valid,?_,x.saved,x.live,x.link,x.target⟩
    simpa (config := {decide := true}) [report,Regs.get_set_ne] using x.stack
  · unfold Output
    rw [report,Regs.get_set_same]
    exact h.answer

theorem Signed.paired (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (v : Signed l base a s) (w : Signed l base b t)
    (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ u v e, List.length e ≤ 16 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e u ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e v ∧ Outcome l a u ∧ Outcome l b v := by
  obtain ⟨x,z⟩ := v.reported
  obtain ⟨y,r⟩ := w.reported
  have same : s.regs.get .rsp = t.regs.get .rsp :=
    v.exit.stack.trans ((congrArg (· - 88#64) stack).trans w.exit.stack.symm)
  obtain ⟨f,n,i,j⟩ := report_return .ok v.pc w.pc same (p.image _ v.view) (q.image _ w.view)
    p.code q.code x y (p.grants x) (q.grants y)
  exact ⟨_,_,_,by rw [n];decide,i,j,x.outcome z,y.outcome r⟩

#print axioms Signed.view
#print axioms Signed.reported
#print axioms Signed.paired

end Crypto.BlsSign.X86_64.Stages
