import Proofs.SHA512Blocks.ARM64OrdinaryTailSite

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.SHA512Block.ARM64 (updateTailArgsCode)
open Crypto.SHA512OneShot.ARM64 (CopyGrants)

def Invocation.tailStart {base : Word} (call : Invocation base) := runDecoded updateTailArgsCode call.updateTailSite

structure OrdinaryTailCopy (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.tailStart
  grants : CopyGrants call.tailStart (call.message.bytes.size % 128)
  source : call.tailStart.readReg64 .x20 = (call.memory.payload call.message).base +
    BitVec.ofNat 64 (128 * (call.message.bytes.size / 128))
  target : call.tailStart.readReg64 .x11 = call.memory.frame.base + 824#64

set_option maxRecDepth 8192 in
theorem ordinaryTailCopy {base : Word} (call : Invocation base) : OrdinaryTailCopy base call := by
  let next := call.tailStart
  let bytes := call.message.bytes.size
  let count := bytes % 128
  let off := 128 * (bytes / 128)
  let stack := call.memory.frame
  let input := call.memory.payload call.message
  have t := ordinaryTailSite call
  have position : call.updateTailSite.pc = base + 160#64 + 180#64 := by rw [BitVec.add_assoc]; exact t.pc
  obtain ⟨args, effect, _, _⟩ := updateTailArguments call.updateTailSite position t.text t.live
  have code : LinkedPath call.updateTailSite next := by
    obtain ⟨_, _, body, forms⟩ := args
    exact LinkedPath.from body (linkLocal forms)
  have whole := t.path.trans code
  obtain ⟨events, native⟩ := whole
  have source : next.readReg64 .x20 = input.base + BitVec.ofNat 64 off := effect.source.trans t.data
  have dest : next.readReg64 .x11 = stack.base + 824#64 := by
    rw [show next.readReg64 .x11 = _ from effect.target, t.context, frameAddress call.view 304 (by decide),
      BitVec.add_assoc]
    rfl
  have fit : count < 128 := Nat.mod_lt _ (by decide)
  have length : next.readReg64 .x10 = BitVec.ofNat 64 count := by
    rw [show next.readReg64 .x10 = _ from effect.count, t.length]
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count < 2^64)]
  have sum : count + off = bytes := Nat.mod_add_div bytes 128
  have start (i : Fin count) : next.readReg64 .x20 + BitVec.ofNat 64 i.val = input.base + BitVec.ofNat 64 (off + i.val) := by
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
  have stop (i : Fin count) : next.readReg64 .x11 + BitVec.ofNat 64 i.val = stack.base + BitVec.ofNat 64 (824 + i.val) := by
    rw [dest, BitVec.add_assoc, ← show BitVec.ofNat 64 824 = 824#64 from rfl, ← BitVec.ofNat_add]
  refine ⟨⟨events, native⟩, ⟨by omega, length, ?_, ?_, ?_⟩, source, dest⟩
  · intro i
    rw [start]
    exact native.keepsReadable _ 1 (call.spanRead input call.caller.memory.payload_valid
      (fun _ hit => .inr (.inl hit)) _ 1 (by change off + i.val + 1 ≤ bytes; have := i.isLt; omega))
  · intro i
    rw [stop]
    exact native.keepsWritable _ 1 (call.spanWrite stack call.caller.memory.frameValid (fun _ hit => .inr hit)
      _ 1 (by change 824 + i.val + 1 ≤ 1056; have := i.isLt; omega))
  · intro i
    rw [start, dest]
    let p := input.base + BitVec.ofNat 64 (off + i.val)
    have inside : input.Contains p := caller_region_contains_offset _ call.caller.memory.payload_valid _
      (by change off + i.val < bytes; have := i.isLt; omega)
    have away : ¬stack.Contains p :=
      fun hit => call.caller.memory.frameInput p ⟨hit, call.caller.memory.payload_inside inside⟩
    have sub : 824 + count ≤ stack.bytes := by change 824 + count ≤ 1056; omega
    exact caller_outside_delta (regionSlice stack 824 count)
      (regionSlice_valid stack 824 count call.caller.memory.frameValid sub) p
      (fun hit => away (regionSlice_inside stack 824 count call.caller.memory.frameValid sub p hit))

end Crypto.SHA512Blocks.ARM64.Caller
