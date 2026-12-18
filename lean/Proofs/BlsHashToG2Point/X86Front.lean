import Proofs.BlsHashToG2Point.X86Initial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}

theorem Initial.capture (p : Initial base auth g msg dst a) : Captured a (Crypto.ChaCha20.X86_64.execute capture a) := by
  exact capture_effect a p.live

theorem capture_pair (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) :
    ∃ e, List.length e = 9 ∧ Path l base top auth a e (Crypto.ChaCha20.X86_64.execute capture a) ∧ Path l base top auth b e (Crypto.ChaCha20.X86_64.execute capture b) := by
  have same : a.regs.get .rsp = b.regs.get .rsp := by
    have h := p.topEq.symm.trans q.topEq
    unfold savedAt at h
    simpa only [BitVec.sub_add_cancel] using congrArg (· + BitVec.ofNat 64 56) h
  have x := p.ready (.start _) p.live
  have y := q.ready (.start _) q.live

  have left := Wrapper.capture_linked p.pc p.live x.loaded x.code (Wrapper.capture_grants _ _ p.live p.save)
  have right := Wrapper.capture_linked q.pc q.live y.loaded y.code (Wrapper.capture_grants _ _ q.live q.save)
  rw [same] at left
  exact ⟨_,rfl,.wrapper x left,.wrapper y right⟩

theorem Initial.header_path (p : Initial base auth g msg dst a) (h : Captured a s) :
    Path l base top auth s (record s.rip Crypto.BlsHashToG2Point.X86_64.header (headerRows s)) (headerState s) := by
  have pc : s.rip = base + 20#64 := by rw [h.pc,p.pc]
  have f := saved_frame p.inputs.room h
  have ready := p.ready f h.live
  apply Path.wrapper ready

  exact Wrapper.header_linked pc h.live ready.loaded ready.code (p.header h)

theorem Initial.atTop (p : Initial base auth g msg dst a) (h : Captured a s) : s.regs.get .rsp = top :=
  h.stack.trans p.topEq.symm

theorem Initial.here (p : Initial base auth g msg dst a) (h : Captured a s) : s.rip = base + 20#64 :=
  h.pc.trans (congrArg (· + _) p.pc)

theorem header_pair (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) (x : Captured a s) (y : Captured b t) :
    ∃ e, List.length e = 8 ∧ Path l base top auth s e (headerState s) ∧ Path l base top auth t e (headerState t) := by
  have left := p.header_path x
  have right := q.header_path y
  have pc := (p.here x).trans (q.here y).symm
  have work := (x.work.trans p.inputs.work).trans (y.work.trans q.inputs.work).symm
  have ma := (x.msg.trans p.inputs.message).trans (y.msg.trans q.inputs.message).symm
  have mb := (x.dst.trans p.inputs.domain).trans (y.dst.trans q.inputs.domain).symm
  have same : record s.rip Crypto.BlsHashToG2Point.X86_64.header (headerRows s) = record t.rip Crypto.BlsHashToG2Point.X86_64.header (headerRows t) := by
    simp only [headerRows,pc,work,ma,mb]
  refine ⟨_,rfl,left,?_⟩
  rw [same]
  exact right

#print axioms Initial.capture
#print axioms capture_pair
#print axioms Initial.header_path
#print axioms Initial.atTop
#print axioms Initial.here
#print axioms header_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
