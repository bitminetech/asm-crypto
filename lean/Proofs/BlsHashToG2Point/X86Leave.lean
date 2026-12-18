import Proofs.BlsHashToG2Point.X86Restore
import Proofs.BlsHashToG2Point.X86Release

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
open Crypto.X86_64.SHA (stablePlatform)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory savedOffset savedBase pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)

def callerLink (a : Cpu) : Region := ⟨a.regs.get .rsp,8⟩

structure ReturnSlot (l : Layout) (a : Cpu) : Prop where
  valid : (callerLink a).Valid
  work : l.work.Disjoint (callerLink a)
  point : (BlsG2Double.pointRegion l.point).Disjoint (callerLink a)
  stack : (stackRegion (a.regs.get .rsp) 2808).Disjoint (callerLink a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

theorem Exit.link (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a) (r : ReturnSlot l a) :
    s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64) = a.mem.readSize .q (a.regs.get .rsp) := by
  have address : s.regs.get .rsp + 8#64 + 48#64 = a.regs.get .rsp := by
    rw [h.stack,p.topEq]
    unfold savedAt
    bv_omega
  rw [address]
  rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
  apply read64_eq_of_cells
  intro i
  have hit := caller_region_contains_offset _ r.valid i.val i.isLt
  exact h.frame.frame _ (fun bad => r.work _ ⟨bad,hit⟩) (fun bad => r.stack _ ⟨bad,hit⟩)
    (fun _ bad => r.point _ ⟨bad,hit⟩)

theorem Exit.target (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a) (r : ReturnSlot l a) :
    canonical (s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64)) = true := by rw [h.link p r];exact r.target

theorem Exit.grants (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a) :
    BlsG1Uncompress.X86_64.DataGrants auth finish s := by
  apply Wrapper.return_grants auth s h.ready.live
  rw [h.stack]
  exact p.restore

theorem leave_pair (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) (ra : ReturnSlot l a) (rb : ReturnSlot l b)
    (left : Exit l base auth c top a s) (right : Exit l base auth c top b t) :
    ∃ e, List.length e = 8 ∧ Path l base top auth s e (execute finish s) ∧
      Path l base top auth t e (execute finish t) := by
  obtain ⟨e,x,y,eq⟩ := Wrapper.profile_return_paired hasADX s t left.pc right.pc
    left.ready.loaded right.ready.loaded left.ready.code right.ready.code
    left.ready.live right.ready.live (left.target p ra) (right.target q rb)
    (left.stack.trans right.stack.symm) (left.grants p) (right.grants q)
  exact ⟨e,eq,.wrapper left.ready x,.wrapper right.ready y⟩

#print axioms Exit.link
#print axioms Exit.target
#print axioms Exit.grants
#print axioms leave_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
