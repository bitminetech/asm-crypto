import Proofs.SHA512OneShot.X86CallerSavedSlots

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.X86_64 (savedReg byteView_read64)
open Crypto.SHA512Block.X86_64 (wrapperInitSite)
open Crypto.Ed25519.PublicKey.X86_64 (wrapperInitSite_memory)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory savedOffset savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def callerReturned (s : Cpu) (m : ByteList) := callReturn 216#64 7 (callerFinalized s m)

structure CallerReturn (s t : Cpu) (m : ByteList) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  memory : t.mem = (callerDigestDone s m).mem
  status : t.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

set_option maxRecDepth 8192 in
theorem callerResult_keepsOutside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (p : Val)
    (out : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) (digest : 64 ≤ (p - s.regs.get .rsi).toNat) :
    (callerDigestDone s m).mem.read p = s.mem.read p := by
  have root (width offset : Val) (total : width + offset = 1032#64) :
      s.regs.get .rsp - width = s.regs.get .rsp - 1032#64 + offset := by
    rw [← total, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have atHash : 64 ≤ (p - (s.regs.get .rsp - 264#64)).toNat := by
    rw [root 264#64 768#64 rfl]
    exact frameOffset p _ 768 1032 64 (by decide) (by decide) out
  have atBuffer : 128 ≤ (p - (s.regs.get .rsp - 264#64 + 72#64)).toNat := by
    rw [root 264#64 768#64 rfl, BitVec.add_assoc]
    exact frameOffset p _ 840 1032 128 (by decide) (by decide) out
  exact (callerDigest_frame call p ((show 704 ≤ 1032 by decide).trans out) atHash atBuffer digest).byte.trans
    (callerFinalizeSaved_outside call p out)

private theorem outerRestoreBase (sp : Val) : sp - 264#64 + 216#64 = sp - 48#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem callerLinkAddress (sp : Val) : sp - 264#64 + 216#64 + 48#64 = sp := by
  rw [outerRestoreBase, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem callerLinkWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    (callerDigestDone s m).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
  have hit : (returnRegion s).Contains p :=
    caller_region_contains_offset _ call.linkValid _ j.isLt
  have out := caller_outside_delta (callMemory base s extent).frame call.memory.frameValid p
    (fun h => call.linkFrame p ⟨hit, h⟩)
  have digest := caller_outside_delta (callMemory base s extent).digest call.memory.digestValid p
    (fun h => call.linkDigest p ⟨hit, h⟩)
  exact congrArg (fun b => some (none, b)) (callerResult_keepsOutside call p out digest)

set_option maxRecDepth 8192 in
private theorem callerSavedWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (i : Fin 6) :
    (callerDigestDone s m).mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
  have word : (callerDigestDone s m).mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) =
      (wrapperInitSite s).mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (fun b => some (none, b))
    exact callerSavedSlot_byte call _ (by unfold savedOffset; have := j.isLt; have := i.isLt; omega)
  rw [word, wrapperInitSite_memory s call.running, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

private theorem retireCaller (s body inner : Cpu) (m : ByteList)
    (stack : inner.regs.get .rsp = s.regs.get .rsp - 264#64) (alive : inner.ms = none)
    (mem : inner.mem = body.mem) (out : body.mem = (callerDigestDone s m).mem)
    (ret : body.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (valid : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) :
    CallerReturn s (callReturn 216#64 7 inner) m := by
  have restoreBase : inner.regs.get .rsp + 216#64 = s.regs.get .rsp - 48#64 :=
    (congrArg (fun p : Val => p + 216#64) stack).trans (outerRestoreBase _)
  have linkSlot : inner.regs.get .rsp + 216#64 + 48#64 = s.regs.get .rsp :=
    (congrArg (fun p : Val => p + 216#64 + 48#64) stack).trans (callerLinkAddress _)
  have link : inner.mem.readSize .q (inner.regs.get .rsp + 216#64 + 48#64) =
      s.mem.readSize .q (s.regs.get .rsp) := by rw [linkSlot, mem, ret]
  have restored := callReturn_effect inner 216#64 7 alive (by rw [link]; exact valid)
  refine ⟨restored.returns.trans link, ?_, restored.live, restored.memory.trans (mem.trans out), restored.status, ?_⟩
  · have h := congrArg (fun p : Val => p + 56#64) restoreBase
    have pos (p : Val) : p - 48#64 + 56#64 = p + 8#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact restored.stack.trans (h.trans (pos _))
  · intro i
    have selected := restored.saved i
    have address : inner.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i) :=
      congrArg (fun p : Val => p + BitVec.ofNat 64 (savedOffset i)) restoreBase
    rw [address, mem] at selected
    exact selected.trans (saved i)

set_option maxRecDepth 8192 in
theorem callerReturn {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : CallerReturn s (callerReturned s m) m := by
  have finish := callerFinalReturn call
  exact retireCaller s (callerDigestDone s m) (callerFinalized s m) m finish.stack finish.live finish.memory rfl
    (callerLinkWord call) call.linkCanonical (callerSavedWord call)

end Crypto.SHA512OneShot.X86_64
