import Proofs.Ed25519PublicKey.X86SeedWrapperInitAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read64 read64_write64)
open Crypto.SHA512.X86_64 (buffer pool linkPtr)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.X86_64 (direct_call)

structure WrapperInitEntryView (base : Val) (s : Cpu) : Prop where
  pc : (wrapperInitEntry s).rip = base + 80#64
  live : (wrapperInitEntry s).ms = none
  link : (wrapperInitEntry s).mem.readSize .q ((wrapperInitEntry s).regs.get .rsp) = base + 31#64
  state : buffer (wrapperInitEntry s) = s.regs.get .rsp - 264#64
  stack : (wrapperInitEntry s).regs.get .rsp = s.regs.get .rsp - 272#64

set_option maxRecDepth 8192 in
theorem seedWrapperInit_entryView {base auth s} (c : SeedWrapperInitMemory base auth s) :
    WrapperInitEntryView base s := by
  have view := wrapperInitSite_view c
  have p := seedWrapperInit_placement c
  have link := seedCall_replays wrapperImage base auth _ 26 49#64 (by decide) wrapper_calls.1 p.call
  have args := call_operands (wrapperInitSite s) 49#64 view.live p.call.canonical
  have stack : (wrapperInitEntry s).regs.get .rsp = s.regs.get .rsp - 272#64 :=
    link.stack.trans (by rw [view.sp, BitVec.sub_sub]; rfl)
  have ret : (wrapperInitEntry s).mem.readSize .q ((wrapperInitEntry s).regs.get .rsp) = base + 31#64 :=
    link.returnWord.trans (by rw [view.pc, BitVec.add_assoc]; rfl)
  exact ⟨p.initPC, p.initLive, ret, args.1.trans view.state, stack⟩

private theorem linkGap (sp : Val) (j : Fin 8) :
    72 ≤ (sp - 272#64 + BitVec.ofNat 64 j.val - (sp - 264#64)).toNat := by
  have delta : sp - 264#64 = (sp - 272#64) + 8#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [delta]
  have cancels (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  rw [cancels]
  exact (show ∀ i : Fin 8, 72 ≤ (BitVec.ofNat 64 i.val - 8#64).toNat by decide +kernel) j

structure SeedInitReferenceRead (base : Val) (s : Cpu) : Prop where
  tableSeparate : ∀ j : Fin 64, 72 ≤
    (base + 0x990#64 + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 264#64)).toNat
  returnCanonical : canonical (base + 31#64) = true

structure WrapperInitializedView (base : Val) (s : Cpu) : Prop where
  count : (wrapperInitialized s).mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64) = 0#64
  status : (wrapperInitialized s).regs.get .rax = 0#64
  pc : (wrapperInitialized s).rip = base + 31#64
  stack : (wrapperInitialized s).regs.get .rsp = s.regs.get .rsp - 264#64
  live : (wrapperInitialized s).ms = none
  saved : ∀ r, Crypto.SHA512.X86_64.savedOnEntry r → r ≠ .rsp →
    (wrapperInitialized s).regs.get r = (wrapperInitEntry s).regs.get r
  memory : byteView (wrapperInitialized s).mem =
    writeWords (byteView (wrapperInitEntry s).mem) (s.regs.get .rsp - 264#64)
      (Crypto.SHA512.X86_64.outputWord (wrapperInitEntry s)) 9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapper_initializedView {base auth s} (c : SeedWrapperInitMemory base auth s)
    (data : SeedInitReferenceRead base s) : WrapperInitializedView base s := by
  let entry := wrapperInitEntry s
  have shape := seedWrapperInit_entryView c
  have input : Crypto.SHA512.X86_64.Operands entry := by
    refine ⟨shape.live, ?_, ?_, fun j => ?_⟩
    · unfold linkPtr
      rw [shape.link]
      exact data.returnCanonical
    · intro i bound j
      have address : pool entry = base + 0x990#64 := by
        rw [pool, show entry.rip = _ from shape.pc, BitVec.add_assoc]
        rfl
      rw [shape.state, address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact data.tableSeparate ⟨8 * i + j.val, by have := j.isLt; omega⟩
    · unfold linkPtr
      rw [shape.stack, shape.state]
      exact linkGap (s.regs.get .rsp) j
  obtain ⟨mem, zero, pc, stack, live, saved, _⟩ := Crypto.SHA512.X86_64.x86_effect entry input
  have memory : byteView (wrapperInitialized s).mem = writeWords (byteView entry.mem)
      (s.regs.get .rsp - 264#64) (Crypto.SHA512.X86_64.outputWord entry) 9 := by
    change byteView (Crypto.SHA512.X86_64.x86Run entry).mem = _
    rw [mem, shape.state]
  refine ⟨?_, zero, pc.trans shape.link, ?_, live, saved, memory⟩
  · rw [byteView_read64, memory]
    exact writeWords_word _ _ _ 9 8 (by decide) (by decide)
  · have restored : linkPtr entry + 8#64 = s.regs.get .rsp - 264#64 := by
      change entry.regs.get .rsp + 8#64 = _
      rw [show entry.regs.get .rsp = _ from shape.stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact stack.trans restored

end Crypto.Ed25519.PublicKey.X86_64
