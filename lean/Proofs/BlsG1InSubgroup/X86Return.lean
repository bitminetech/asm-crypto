import Proofs.BlsG1InSubgroup.X86BooleanWrite

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (slice_valid slices_disjoint slice_inside)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link restored_register restored_status restored_live savedBase savedOffset)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 16000

structure NativeResult {adx : Bool} {base : Val} (c : Invocation adx base) (t : Cpu) : Prop where
  reply : t.mem.readSize .q (c.cpu.regs.get .rsi) = boolWord ((initialPoint c).inSubgroup)
  status : t.regs.get .rax = 0#64
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  link : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved (i : Fin 6) : t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : t.ms = none

theorem Invocation.link_after {adx : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} {events : List Event} (run : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events s) :
    s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  have valid : (callerLink c.cpu).Valid := by
    rw [caller_link_slice]
    exact slice_valid _ _ _ c.stackValid (by decide : 2280 + 8 ≤ 2288) (by decide)
  have apart : (ownedStack c.cpu).Disjoint (callerLink c.cpu) := by
    rw [caller_link_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide : 0+2280 ≤ 2280)
      (by decide : 2280+8 ≤ 2288) (by decide) (by decide)
  have same := read_word_of_frame (before := c.cpu.mem) (after := s.mem) valid (fun p inside => by
    have full : (fullStack c.cpu).Contains p :=
      slice_inside _ _ _ c.stackValid (by decide : 2280+8 ≤ 2288) (by decide) p (caller_link_slice c.cpu ▸ inside)
    have noStore : ¬c.clipped.writable p := by
      rintro ⟨_,dest | stack⟩
      · exact c.outputStack p ⟨dest,full⟩
      · exact apart p ⟨stack,inside⟩
    have kept := run.keeps_unwritable p noStore
    simp only [byteView,Arm64.Memory.ofFn,kept]) 0 (by change 8 ≤ 8; decide)
  simpa only [callerLink,BitVec.add_zero] using same

attribute [local irreducible] execute

theorem caller_release {adx : Bool} {base : Val} {c : Invocation adx base} {s t : Cpu} {events : List Event}
    (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events t)
    (w : Written c s t) :
    LinkedReplay (linkedFamily adx base) c.clipped t (wrapperEvents releaseCode t) (execute releaseCode t) ∧
      NativeResult c (execute releaseCode t) := by
  have linkAt : t.regs.get .rsp + 392#64 = c.cpu.regs.get .rsp := by rw [w.stack]; bv_omega
  have currentLink := c.link_after prefixRun
  have canonicalReturn : canonical (t.mem.readSize .q (t.regs.get .rsp + 392#64)) = true := by
    rw [linkAt,currentLink]
    exact c.returnCanonical
  have release := release_effect t w.live canonicalReturn
  have live : (execute releaseCode t).ms = none := by
    rw [release,restored_live]
    exact w.live
  obtain ⟨_,path,_,seen⟩ := wrapper_replay (checked_release adx) w.pc
    (c.image_after prefixRun .wrapper) (c.code_rights .wrapper)
    (wrapper_data_of_grants (c.release_data t w.live w.stack)) live
  rw [seen] at path
  obtain ⟨sp,pc,memory⟩ := restored_stack_and_link t 344#64 7
  refine ⟨lift_wrapper path,⟨?_,?_,?_,?_,?_,live⟩⟩
  · rw [release,memory,w.memory,readSize_writeSize_q]
  · rw [release,restored_status,w.status]
  · rw [release,sp,w.stack]
    bv_omega
  · rw [release,pc]
    change t.mem.readSize .q (t.regs.get .rsp + 344#64 + 48#64) = _
    rw [BitVec.add_assoc,show 344#64 + 48#64 = 392#64 by decide,linkAt,currentLink]
  · intro i
    rw [release,restored_register]
    have addr : t.regs.get .rsp + 344#64 = savedBase c.cpu := by
      rw [w.stack]
      unfold savedBase
      bv_omega
    rw [addr]
    exact saved_word c w.savedArea i

#print axioms Invocation.link_after
#print axioms caller_release

end Crypto.BlsG1InSubgroup.X86_64
