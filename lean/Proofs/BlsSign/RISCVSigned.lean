import Proofs.BlsSign.RISCVEncEntry
import Proofs.BlsSign.RISCVSmall
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

structure Signed (l : Layout) (base : Address) (a s : CPU) : Prop where
  exit : Exit a s
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .ok)
  answer : Answer l (inputKey l a) (a.reg 2) 3232 a.mem s.mem 0#64

theorem Signed.view (h : Signed l base a s) : View l a s :=
  ⟨h.answer.access,h.answer.frame⟩

theorem Signed.reported (h : Signed l base a s) :
    Exit a (report .ok s) ∧ Output l a (report .ok s) := by
  have x := h.exit
  constructor
  · refine ⟨x.valid,?_,x.saved,?_,?_⟩
    · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using x.stack
    · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using x.gp
    · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using x.tp
  · unfold Output
    rw [report,Crypto.RISCV64.reg_put]
    exact h.answer

theorem Signed.paired (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (v : Signed l base a s) (w : Signed l base b t)
    (stack : a.reg 2 = b.reg 2) :
    ∃ u v e, List.length e ≤ 16 ∧ Replay base s e u ∧
      Replay base t e v ∧ Outcome l a u ∧ Outcome l b v := by
  obtain ⟨x,z⟩ := v.reported
  obtain ⟨y,r⟩ := w.reported
  have same : s.reg 2 = t.reg 2 :=
    v.exit.stack.trans ((congrArg (· - 144#64) stack).trans w.exit.stack.symm)
  have reads {a s : CPU} (p : Entry l msg dst base a) (v : Signed l base a s) :
      ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 32 slot) .double).permitted s.mem = true := by
    rw [v.exit.stack]
    exact fun slot hit => retained_access v.answer.access _ (p.restore slot hit)
  obtain ⟨f,n,i,j⟩ := report_return .ok v.pc w.pc same (p.image _ v.view) (q.image _ w.view)
    (p.code _ v.view) (q.code _ w.view) (reads p v) (reads q w)
  exact ⟨_,_,_,by rw [n],i,j,x.outcome z p.aligned,y.outcome r q.aligned⟩

#print axioms Signed.view
#print axioms Signed.reported
#print axioms Signed.paired

end Crypto.BlsSign.RISCV64.Stages
