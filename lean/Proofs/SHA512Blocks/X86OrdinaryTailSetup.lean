import Proofs.SHA512Blocks.X86OrdinaryTailEntry

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText observedDataGrants)

set_option maxRecDepth 8192 in
theorem tailEntryText {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    loaded update (base + 176#64) (afterBlocks (updateEntry s)) := by
  let entry := updateEntry s
  by_cases empty : blockCount entry = 0#64
  · change loaded update (base + 176#64) (afterBlocks entry)
    rw [afterBlocks, if_pos empty]
    exact (ordinaryUpdateGate caller).text
  · let core := compressorEntry entry
    let n := blockCount entry
    have sub := ordinaryBlockSubcall caller empty
    have shape := ordinaryBlockDispatch caller empty
    have roll := sub.result
    have stack : frame core = regionSlice (callMemory base s extent).frame 0 696 := by
      unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
      rw [show core.regs.get .rsp = _ from shape.stack, BitVec.sub_sub, BitVec.sub_sub]
      change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) =
        ⟨(callMemory base s extent).frame.base + 0#64, 696⟩
      rw [BitVec.add_zero]
      rfl
    have hash : (addresses core).hashRegion = regionSlice (callMemory base s extent).frame 768 64 := by
      unfold Addresses.hashRegion addresses hashAddress regionSlice
      exact congrArg (fun p : Val => Region.mk p 64) (shape.context.trans (callerFrameAddress s 264 (by decide)))
    change loaded update (base + 176#64) (afterBlocks entry)
    rw [afterBlocks, if_neg empty]
    intro i fit
    let p := base + 176#64 + BitVec.ofNat 64 i
    have image : (callMemory base s extent).image.Contains p :=
      ((codeAuthority caller update 176 (by decide +kernel)).code i fit).2
    have frameApart : ¬ (frame core).Contains p := fun inStack =>
      caller.memory.frameImage p ⟨regionSlice_inside _ 0 696 caller.memory.frameValid (by change 0 + 696 ≤ 1032; decide) p (stack ▸ inStack), image⟩
    have stateApart : ¬ (addresses core).hashRegion.Contains p := fun inHash =>
      caller.memory.frameImage p ⟨regionSlice_inside _ 768 64 caller.memory.frameValid (by change 768 + 64 ≤ 1032; decide) p (hash ▸ inHash), image⟩
    have unchanged := roll.outside p (caller_outside_delta _ sub.entry.geometry.frameValid p frameApart)
      (caller_outside_delta _ sub.entry.geometry.hashValid p stateApart)
    exact (congrArg UInt8.ofBitVec unchanged).trans
      ((congrArg UInt8.ofBitVec (ordinaryBlockImageByte caller empty p image)).trans (caller.image.stream i fit))

private theorem tailCount (len : Nat) (fits : len < 2^64) :
    BitVec.ofNat 64 len &&& 127#64 = BitVec.ofNat 64 (len % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
    show (127#64).toNat = 2^7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt len (by decide : 0 < 128); omega)).symm

def tailLength (m : ByteList) := m.bytes.size % 128

structure OrdinaryTailSetup (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  args : RepairedUpdateAccess (base + 176#64) rights (afterBlocks (updateEntry s)) updateCopyArgsCode
  input : TailCopyInput (tailCopyStart (afterBlocks (updateEntry s))) (tailLength m)
  pc : (tailCopyStart (afterBlocks (updateEntry s))).rip = base + 365#64
  source : (tailCopyStart (afterBlocks (updateEntry s))).regs.get .rbp =
    s.regs.get .rdi + BitVec.ofNat 64 (m.offset + 128 * (m.bytes.size / 128))
  destination : (tailCopyStart (afterBlocks (updateEntry s))).regs.get .rdi = s.regs.get .rsp - 192#64
  stack : (tailCopyStart (afterBlocks (updateEntry s))).regs.get .rsp = s.regs.get .rsp - 328#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem ordinaryTailSetup {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryTailSetup base (logicalAuthority base s m extent) s m := by
  let before := afterBlocks (updateEntry s)
  let start := tailCopyStart before
  let c := callMemory base s extent
  let dest := regionSlice c.frame 840 (tailLength m)
  have shape := ordinaryTailEntry caller
  have data := updateCopyArgs_effect before shape.live
  have live : start.ms = none := data.live
  have text := codeAuthority caller update 176 (by decide +kernel)
  have pc : start.rip = base + 365#64 := by
    rw [show start.rip = _ from data.pc, shape.pc, BitVec.add_assoc]
    rfl
  have destination : start.regs.get .rdi = s.regs.get .rsp - 192#64 := by
    rw [show start.regs.get .rdi = _ from data.dest, shape.context]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have place : start.regs.get .rdi = dest.base := destination.trans (callerFrameAddress s 192 (by decide))
  have source : start.regs.get .rbp =
      s.regs.get .rdi + BitVec.ofNat 64 (m.offset + 128 * (m.bytes.size / 128)) := data.source.trans shape.tail
  have n : tailLength m < 128 := Nat.mod_lt _ (by decide)
  have room : 840 + tailLength m ≤ c.frame.bytes := by change 840 + tailLength m ≤ 1032; omega
  have destValid := regionSlice_valid _ 840 (tailLength m) caller.memory.frameValid room
  have apart (i : Fin (tailLength m)) :
      tailLength m ≤ (start.regs.get .rbp + BitVec.ofNat 64 i.val - start.regs.get .rdi).toNat := by
    rw [place]
    apply caller_outside_delta _ destValid
    intro overlaps
    have j := i.isLt
    have split := Nat.mod_add_div m.bytes.size 128
    have msg : 128 * (m.bytes.size / 128) + i.val < m.bytes.size := by unfold tailLength at j; omega
    have address : (c.payload m).Contains (start.regs.get .rbp + BitVec.ofNat 64 i.val) := by
      rw [source, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.add_assoc]
      exact caller_region_contains_offset _ caller.memory.payload_valid _ msg
    exact caller.memory.frameInput _ ⟨regionSlice_inside _ 840 _ caller.memory.frameValid room _ overlaps,
      caller.memory.payload_inside address⟩
  have here : start.rip = base + 176#64 + 189#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have canLoop : canonical start.rip = true := by rw [here]; exact (text.code 189 (by decide +kernel)).1
  have canStop : canonical (start.rip + 22#64) = true := by
    rw [here, BitVec.add_assoc]
    exact (text.code 211 (by decide +kernel)).1
  have args : RepairedUpdateAccess (base + 176#64) (logicalAuthority base s m extent) before updateCopyArgsCode := by
    have noData : observedDataGrants (logicalAuthority base s m extent) updateCopyArgsCode before := by
      exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    exact fragmentPlacement_fromText (show checkedFragment seedDecode update 178 updateCopyArgsCode = true by decide +kernel)
      (by rw [show before.rip = _ from shape.pc, BitVec.add_assoc]; rfl) (tailEntryText caller) text noData live
  exact ⟨args, ⟨n, live, data.count.trans (by rw [shape.length]; exact tailCount _ caller.memory.countFits),
    canLoop, canStop, apart⟩, pc, source, destination, data.stack.trans shape.stack⟩

end Crypto.SHA512Blocks.X86_64.Caller
