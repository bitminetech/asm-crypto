import Proofs.SHA512Update.ARM64DirectAdmission

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported
  (runDecoded caller_region_contains_offset caller_region_read caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.SHA512OneShot.ARM64 (CopyGrants copyPrefix copyPrefix_effect tailArguments_effect)
open Crypto.SHA512Block.ARM64 (seedCopyTest_effect updateTailArgsCode)
open Crypto.SHA512Blocks.ARM64.Caller (UpdateTailGrants updateReady)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay subAligned)

structure TailSite (entry t : Arm64.State) (message : ByteList) (start n : Nat) : Prop where
  stack : t.sp = entry.sp - 112#64
  context : t.readReg64 .x19 = entry.readReg64 .x0
  source : t.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + start)
  readFits : start + n ≤ message.bytes.size
  small : n ≤ 127
  count : t.readReg64 .x21 &&& 127#64 = BitVec.ofNat 64 n
  saved : ∀ i : Fin 12, t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = entry.readReg64 (savedRegister i.val)

theorem tail_admission {base : Word} {entry t : Arm64.State} {message : ByteList} {extent start n : Nat}
    {events} (g : CallerMemory base entry message extent) (reached : LinkedReplay entry events t)
    (site : TailSite entry t message start n) : UpdateTailGrants entry t n := by
  let copy := runDecoded updateTailArgsCode t
  let dst := regionSlice (initialContext entry) 72 n
  let input := descriptorRegion entry extent
  let startOffset := message.offset + start
  let src := regionSlice input startOffset n
  have dstFits : 72 + n ≤ (initialContext entry).bytes := by
    change 72 + n ≤ 200
    have := site.small
    omega
  have readFits : startOffset + n ≤ input.bytes := by
    have := site.readFits
    have := g.layout.2.2.2
    have := g.layout.2.2.1
    have := g.messageFits
    change message.offset + start + n ≤ extent
    omega
  have dstValid := regionSlice_valid _ _ _ g.contextValid dstFits
  have srcValid := regionSlice_valid _ _ _ g.descriptorValid readFits
  have args := tailArguments_effect t
  have source : copy.readReg64 .x20 = src.base := args.source.trans site.source
  have dest : copy.readReg64 .x11 = dst.base := args.target.trans
    (congrArg (· + 72#64) site.context)
  have stable : copy.mem = t.mem := args.memory
  have srcByte (i : Fin n) : input.Contains (src.base + BitVec.ofNat 64 i.val) :=
    regionSlice_inside _ _ _ g.descriptorValid readFits _ (caller_region_contains_offset _ srcValid _ i.isLt)
  have copyGrants : CopyGrants copy n := by
    refine ⟨site.small, args.count.trans site.count, ?_, ?_, ?_⟩
    · intro i
      rw [source, stable]
      exact reached.keepsReadable _ _ (g.descriptorRead _ (srcByte i))
    · intro i
      rw [dest, stable]
      have loc := caller_region_contains_offset dst dstValid i.val i.isLt
      exact reached.keepsWritable _ _ (g.contextWrite _ (regionSlice_inside _ _ _ g.contextValid dstFits _ loc))
    · intro i
      rw [source, dest]
      apply caller_outside_delta dst dstValid
      intro hit
      exact g.contextDescriptor _ ⟨regionSlice_inside _ _ _ g.contextValid dstFits _ hit, srcByte i⟩
  have moved := copyPrefix_effect copy n copyGrants n (Nat.le_refl n)
  have done := seedCopyTest_effect (copyPrefix copy n)
  have aligned := subAligned entry.sp 112 (by have := g.stackSpace; omega) (by decide) (beq_iff_eq.mp g.spAligned)
  have memory : (updateReady t n).mem = (copyPrefix copy n).mem := done.memory
  have savedValid := g.opening.saveValid
  refine ⟨copyGrants, aligned, done.stack.trans (moved.stack.trans (args.stack.trans site.stack)), ?_, ?_⟩
  · intro i
    have read := caller_region_read entry.mem (saveArea entry) savedValid g.updateMemory.savedRead
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
    rw [memory]
    exact moved.read _ 8 (by rw [stable]; exact reached.keepsReadable _ _ read)
  · intro i
    rw [← site.saved i, site.stack]
    apply read64_eq_of_cells
    intro j
    let p := entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have pos : (saveArea entry).Contains p := by
      change (saveArea entry).Contains ((saveArea entry).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ savedValid _ (by
        have := i.isLt
        have := j.isLt
        change 8 * i.val + j.val < 112
        omega)
    have away : ¬ dst.Contains p := fun hit =>
      g.opening.separateContext _ ⟨regionSlice_inside _ _ _ g.contextValid dstFits _ hit, pos⟩
    have gap : n ≤ (p - copy.readReg64 .x11).toNat := by
      rw [dest]
      exact caller_outside_delta dst dstValid p away
    rw [memory]
    exact (moved.outside p gap).trans (congrArg (fun m : Arm64.Memory => m.cells p) stable)

end Crypto.SHA512Update.ARM64
