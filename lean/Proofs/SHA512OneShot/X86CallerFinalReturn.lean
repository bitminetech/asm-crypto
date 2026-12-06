import Proofs.SHA512OneShot.X86CallerFinalFrame

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (sha512 firstPadBlock lastPadBlock)
open Crypto.SHA512Block.X86_64 (wrapperInitSite)
open Crypto.X86_64 (savedReg byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)

def callerFinalized (s : Cpu) (m : ByteList) := callReturn 8#64 4 (callerDigestDone s m)

private theorem relativeBelow (p : Val) (u v : Nat) (h : u < v) (fits : v ≤ 1040) :
    128 ≤ (p + BitVec.ofNat 64 u - (p + BitVec.ofNat 64 v)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : u < 2^64),
    Nat.mod_eq_of_lt (by omega : v < 2^64), Nat.mod_eq_of_lt (by omega : 2^64 - v + u < 2^64)]
  omega

private theorem finalSavedBase {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    savedBase (callerFinalizeEntry s m) = s.regs.get .rsp - 320#64 := by
  rw [savedBase, launchStack call, BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
private theorem innerFrameWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (off : Nat) (fits : off + 8 ≤ 56) :
    (callerDigestDone s m).mem.readSize .q (s.regs.get .rsp - 320#64 + BitVec.ofNat 64 off) =
      (callerFinalizeSaved s m).mem.readSize .q (s.regs.get .rsp - 320#64 + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := s.regs.get .rsp - 320#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val
  apply congrArg (fun b => some (none, b))
  have near : off + j.val < 56 := by have := j.isLt; omega
  have coordinate : p = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (712 + (off + j.val)) := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_add 712, ← BitVec.add_assoc]
    congr 1
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have work : 704 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat := by
    rw [coordinate, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have ctx : s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 768 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hash : 64 ≤ (p - (s.regs.get .rsp - 264#64)).toNat := by
    rw [ctx, coordinate]
    exact (by decide : 64 ≤ 128).trans (relativeBelow _ _ _ (by omega) (by decide))
  have buf : 128 ≤ (p - (s.regs.get .rsp - 264#64 + 72#64)).toNat := by
    rw [ctx, BitVec.add_assoc, coordinate]
    exact relativeBelow _ (712 + (off + j.val)) 840 (by omega) (by decide)
  have digest : 64 ≤ (p - s.regs.get .rsi).toNat := by
    apply caller_outside_delta (callMemory base s extent).digest call.memory.digestValid p
    intro atOutput
    apply call.memory.digestFrame p ⟨atOutput, ?_⟩
    rw [coordinate]
    exact caller_region_contains_offset _ call.memory.frameValid _
      (by change 712 + (off + j.val) < 1032; omega)
  exact (callerDigest_frame call p work hash buf digest).byte

structure CallerFinalReturn (base : Val) (s t : Cpu) (m : ByteList) : Prop where
  pc : t.rip = base + 53#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 264#64
  live : t.ms = none
  memory : t.mem = (callerDigestDone s m).mem
  status : t.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = (callerFinalizeEntry s m).regs.get (savedReg i)

private theorem innerRestoreAddress (sp : Val) (i : Fin 6) :
    sp - 328#64 + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      sp - 320#64 + BitVec.ofNat 64 (savedOffset i) := by
  unfold savedOffset
  have move : sp - 328#64 + 8#64 = sp - 320#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [move]

set_option maxRecDepth 8192 in
theorem callerFinalReturn_link {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : (callerDigestDone s m).mem.readSize .q ((callerDigestDone s m).regs.get .rsp + 8#64 + 48#64) =
      base + 53#64 := by
  let done := callerDigestDone s m
  let entry := callerFinalizeEntry s m
  let opened := callerFinalizeSaved s m
  have site := callerFinalizeSite call
  have body := finalBody_result opened (BitVec.ofNat 64 m.bytes.size) (firstPadBlock m.bytes.data)
    (lastPadBlock m.bytes.data) (callerFinalBodyInput call)
  have rsp : done.regs.get .rsp = s.regs.get .rsp - 328#64 := body.stack.trans site.stack
  have link : done.mem.readSize .q (done.regs.get .rsp + 8#64 + 48#64) = base + 53#64 := by
    rw [rsp, BitVec.add_assoc]
    have location : s.regs.get .rsp - 328#64 + (8#64 + 48#64) =
        s.regs.get .rsp - 320#64 + BitVec.ofNat 64 48 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [location, innerFrameWord call 48 (by decide)]
    have address : s.regs.get .rsp - 320#64 + 48#64 = s.regs.get .rsp - 272#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [address, ← read64_write64 (callerUpdateBody s m).mem (s.regs.get .rsp - 272#64) (base + 53#64),
      ← show entry.mem = _ from site.launch, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply congrArg (fun byte => some (none, byte))
    rw [show opened.mem = _ from site.memory, ← frame_saved_memory .entry]
    apply Crypto.HMACSHA256.X86_64.frame_saved_outside .entry
    rw [show savedBase entry = _ from finalSavedBase call, moveBase]
    exact (show ∀ j : Fin 8, 48 ≤ (320#64 - 272#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
  exact link

set_option maxRecDepth 8192 in
theorem callerFinalReturn {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : CallerFinalReturn base s (callerFinalized s m) m := by
  let done := callerDigestDone s m
  let entry := callerFinalizeEntry s m
  let opened := callerFinalizeSaved s m
  have site := callerFinalizeSite call
  have body := finalBody_result opened (BitVec.ofNat 64 m.bytes.size) (firstPadBlock m.bytes.data)
    (lastPadBlock m.bytes.data) (callerFinalBodyInput call)
  have rsp : done.regs.get .rsp = s.regs.get .rsp - 328#64 := body.stack.trans site.stack
  have link := callerFinalReturn_link call
  have target : canonical (done.mem.readSize .q (done.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link]
    exact call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid 53
      (by change 53 < 2512; decide)))))
  have restored := callReturn_effect done 8#64 4 body.live target
  refine ⟨restored.returns.trans link, ?_, restored.live, restored.memory, restored.status, ?_⟩
  · rw [show (callerFinalized s m).regs.get .rsp = _ from restored.stack, rsp, BitVec.add_assoc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro i
    have word := restored.saved i
    have position : done.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (savedOffset i) :=
      congrArg (fun p : Val => p + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val))) rsp |>.trans
        (innerRestoreAddress _ i)
    rw [position, innerFrameWord call _ (by unfold savedOffset; omega), show opened.mem = _ from site.memory,
      ← frame_saved_memory .entry, ← show savedBase entry = _ from finalSavedBase call] at word
    exact word.trans (frame_saved_word .entry entry i)

end Crypto.SHA512OneShot.X86_64
