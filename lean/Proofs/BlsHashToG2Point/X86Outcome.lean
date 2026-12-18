import Proofs.BlsHashToG2Point.X86Leave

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

structure Outcome (l : Layout) (a s : Cpu) : Prop where
  answer : Answer l (byteView s.mem) (s.regs.get .rax)
  frame : Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) (if s.regs.get .rax = 0#64 then .success else .failure)
  failure : l.work.Disjoint (BlsG2Double.pointRegion l.point) →
    s.regs.get .rax ≠ 0#64 → Same (byteView a.mem) (byteView s.mem) (BlsG2Double.pointRegion l.point)
  abi : BlsXmd.X86_64.Returned a s
  platform : stablePlatform s = stablePlatform a

theorem Exit.abi (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a) (r : ReturnSlot l a) :
    BlsXmd.X86_64.Returned a (execute finish s) ∧
      stablePlatform (execute finish s) = stablePlatform a := by
  have target := h.target p r
  obtain ⟨_,stack,link,_,live⟩ := return_effect s h.ready.live target
  obtain ⟨_,path,_,_⟩ := Wrapper.profile_return_paired hasADX s s h.pc h.pc
    h.ready.loaded h.ready.loaded h.ready.code h.ready.code
    h.ready.live h.ready.live target target rfl (h.grants p) (h.grants p)
  refine ⟨⟨live,?_,link.trans (h.link p r),?_⟩,
    (BlsXmd.X86_64.stable_of_platform path.keeps_platform).trans h.platform⟩
  · rw [stack,h.stack,p.topEq]
    unfold savedAt
    bv_omega
  · intro i
    exact (return_saved s h.ready.live target i).trans (h.saved_word p i)

theorem Exit.outcome (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a) (r : ReturnSlot l a) :
    Outcome l a (execute finish s) := by
  obtain ⟨abi,platform⟩ := h.abi p r
  obtain ⟨value,_,_,memory,_⟩ := return_effect s h.ready.live (h.target p r)
  refine ⟨?_,?_,?_,abi,platform⟩
  · rw [memory,value];exact h.answer
  · rw [memory,value];exact h.frame
  · rw [memory,value];exact h.failure p

#print axioms Exit.abi
#print axioms Exit.outcome

end Crypto.BlsHashToG2Point.X86_64.Stages
