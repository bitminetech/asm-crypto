import Proofs.SHA512Blocks.X86OrdinaryInit
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512OneShot (frameOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512CallerRebindImage.X86_64 (entry)

open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read64 read64_write64)
open Crypto.SHA512.X86_64 (buffer pool linkPtr)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.X86_64 (direct_call)

structure WrapperInitEntryView (base : Val) (s : Cpu) : Prop where
  pc : (initEntry s).rip = base + 80#64
  live : (initEntry s).ms = none
  link : (initEntry s).mem.readSize .q ((initEntry s).regs.get .rsp) = base + 31#64
  state : buffer (initEntry s) = s.regs.get .rsp - 264#64
  stack : (initEntry s).regs.get .rsp = s.regs.get .rsp - 272#64

set_option maxRecDepth 8192 in
theorem seedWrapperInit_entryView {base auth s} (c : SeedWrapperInitMemory base auth s) :
    WrapperInitEntryView base s := by
  have view := initSite_view c
  have p := seedWrapperInit_placement c
  have link := machineSeedCall_replays seedDecode entry base auth _ 26 49#64 (by decide) wrapperDispatches.1 p.call
  have args := call_operands (initSite s) 49#64 view.live p.call.canonical
  have stack : (initEntry s).regs.get .rsp = s.regs.get .rsp - 272#64 :=
    link.stack.trans (by rw [view.sp, BitVec.sub_sub]; rfl)
  have ret : (initEntry s).mem.readSize .q ((initEntry s).regs.get .rsp) = base + 31#64 :=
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
    (base + 2560#64 + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 264#64)).toNat
  returnCanonical : canonical (base + 31#64) = true

structure WrapperInitializedView (base : Val) (s : Cpu) : Prop where
  count : (initialized s).mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64) = 0#64
  status : (initialized s).regs.get .rax = 0#64
  pc : (initialized s).rip = base + 31#64
  stack : (initialized s).regs.get .rsp = s.regs.get .rsp - 264#64
  live : (initialized s).ms = none
  saved : ∀ r, Crypto.SHA512.X86_64.savedOnEntry r → r ≠ .rsp →
    (initialized s).regs.get r = (initEntry s).regs.get r
  memory : byteView (initialized s).mem =
    writeWords (byteView (initEntry s).mem) (s.regs.get .rsp - 264#64)
      (Crypto.SHA512.X86_64.outputWord (initEntry s)) 9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapper_initializedView {base auth s} (c : SeedWrapperInitMemory base auth s)
    (data : SeedInitReferenceRead base s) : WrapperInitializedView base s := by
  let entry := initEntry s
  have shape := seedWrapperInit_entryView c
  have input : Crypto.SHA512.X86_64.Operands entry := by
    refine ⟨shape.live, ?_, ?_, fun j => ?_⟩
    · unfold linkPtr
      rw [shape.link]
      exact data.returnCanonical
    · intro i bound j
      have address : pool entry = base + 2560#64 := by
        rw [pool, show entry.rip = _ from shape.pc, BitVec.add_assoc]
        rfl
      rw [shape.state, address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact data.tableSeparate ⟨8 * i + j.val, by have := j.isLt; omega⟩
    · unfold linkPtr
      rw [shape.stack, shape.state]
      exact linkGap (s.regs.get .rsp) j
  obtain ⟨mem, zero, pc, stack, live, saved, _⟩ := Crypto.SHA512.X86_64.x86_effect entry input
  have memory : byteView (initialized s).mem = writeWords (byteView entry.mem)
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

theorem callerInitData {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : SeedInitReferenceRead base s := by
  refine ⟨?_, ?_⟩
  · intro j
    let p := base + 2560#64 + BitVec.ofNat 64 j.val
    have inside : (callMemory base s extent).image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2560 = 2560#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.memory.imageValid _ (by
        change 2560 + j.val < 2624
        have := j.isLt
        omega)
    have ctx : s.regs.get .rsp - 264#64 = (callMemory base s extent).frame.base + 768#64 := by
      change s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64
      rw [show 1032#64 = 264#64 + 768#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [ctx]
    exact frameOffset _ _ 768 1032 72 (by decide) (by decide) (call.memory.frame_outside (.inr (.inr inside)))
  · simpa using ((codeAuthority call entry 0 (by decide +kernel)).code 31 (by decide +kernel)).1

theorem callerInitialized {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : WrapperInitializedView base s :=
  seedWrapper_initializedView (callerInitMemory call) (callerInitData call)

end Crypto.SHA512Blocks.X86_64.Caller
