import Proofs.AES128GCMAD.X86HashPhase

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.AES128CTR (blockInPlanes)
open Crypto.AES128CTR.X86_64 (encryptReadPlanes laneAddress)
open Crypto.AES128GCMAE.X86_64 (wrapperStack callStack blockAt)
open Crypto.Reference (gcmBlockValue aes128Expand gcmJ0)
open EthLib.Cryptography.Aes (cipher inc roundKey)
open EthLib.Base.ByteOrder (toBE)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (inputRegion message)

def hashKey {base : Val} (call : Invocation base) := gcmBlockValue (cipher 10 (aes128Expand call.key) (toBE 16 0))

def accumulator {base : Val} (call : Invocation base) (s : Cpu) :=
  gcmBlockValue (blockAt s.mem (wrapperStack call.cpu + 768#64))

def materialFootprint (state : Cpu) (p : Val) : Prop :=
  (workSlot (wrapperStack state) 0 736).Contains p ∨ (workSlot (wrapperStack state) 800 16).Contains p

structure HashMaterial {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  key : blockAt s.mem (wrapperStack call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  counter : blockAt s.mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)
  keys : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encryptReadPlanes s (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)

private theorem material_block {base : Val} (call : Invocation base) {s t : Cpu} (off : Nat) (inside : off + 16 ≤ 736 ∨ off = 800)
    (memory : ∀ p, materialFootprint call.cpu p → t.mem.read p = s.mem.read p) :
    blockAt t.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) = blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i fits
  let p := wrapperStack call.cpu + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have extent : off + 16 ≤ 824 := by omega
  have address : (workSlot (wrapperStack call.cpu) off 16).Contains p :=
    caller_region_contains_offset _ (workspace_region call off 16 extent).1 _ fits
  apply memory p
  rcases inside with first | rfl
  · left
    rw [workspace_slot_eq] at address ⊢
    exact Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ call.stackAccess.valid (by omega) (by omega)
      (by change 664 + 736 ≤ 1536; decide) p address
  · exact .inr address

theorem HashMaterial.preserved {base : Val} {call : Invocation base} {s t : Cpu} (material : HashMaterial call s)
    (memory : ∀ p, materialFootprint call.cpu p → t.mem.read p = s.mem.read p) : HashMaterial call t := by
  refine ⟨(material_block call 704 (by decide) memory).trans material.key,
    (material_block call 720 (by decide) memory).trans material.mask,
    (material_block call 800 (by decide) memory).trans material.counter, ?_⟩
  intro round block
  have same : encryptReadPlanes t (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) =
      encryptReadPlanes s (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) := by
    funext lane
    unfold encryptReadPlanes
    apply Mem.readN_congr _ _ _ 8
    intro byte fits
    let p := laneAddress (wrapperStack call.cpu + BitVec.ofNat 64 (64 * round.val)) lane + BitVec.ofNat 64 byte
    have offset : 64 * round.val + 8 * lane.val + byte < 736 := by have := round.isLt; have := lane.isLt; omega
    have hit : (workSlot (wrapperStack call.cpu) 0 736).Contains p := by
      have here := caller_region_contains_offset _ (workspace_region call 0 736 (by decide)).1 _ offset
      simpa only [p, workSlot, laneAddress, BitVec.ofNat_add, BitVec.add_zero, BitVec.add_assoc] using here
    exact memory p (.inl hit)
  rw [same]
  exact material.keys round block

structure HashState {base : Val} (call : Invocation base) (s : Cpu) (value : AES128GHASH.Block) : Prop where
  stack : s.regs.get .rsp = wrapperStack call.cpu
  live : s.ms = none
  work : WorkRegisters call s
  accum : accumulator call s = value
  material : HashMaterial call s
  frame : ∀ p, ¬(workingRegion call.cpu).Contains p → s.mem.read p = (pushedMemory call.cpu 6).read p

theorem FirstMaterial.hashState {base : Val} {call : Invocation base} {s : Cpu} (first : FirstMaterial call s) : HashState call s 0#128 := by
  refine ⟨first.sp, first.live, first.work, ?_, ⟨first.h, first.mask, first.counter, first.keys⟩, first.frame⟩
  rw [accumulator, first.accum]
  simp only [gcmBlockValue, EthLib.Base.ByteOrder.ofBE_toBE, Nat.zero_mod]

theorem HashState.same_memory {base : Val} {call : Invocation base} {s t : Cpu} {value : AES128GHASH.Block}
    (old : HashState call s value) (mem : t.mem = s.mem) (args : HashArguments call t) : HashState call t value := by
  refine ⟨args.stack, args.live, args.work, ?_, ?_, ?_⟩
  · simpa only [accumulator, mem] using old.accum
  · exact old.material.preserved (fun p _ => congrArg (fun m : Mem => m.read p) mem)
  · intro p off
    rw [mem]
    exact old.frame p off

theorem HashPhaseResult.updated {base : Val} {call : Invocation base} {site : HashSite} {s out : Cpu}
    {value : AES128GHASH.Block} (hash : HashPhaseResult site call s out) (old : HashState call s value) :
    HashState call out (ethUpdate value (hashKey call) (message s.mem (inputRegion s).base (inputRegion s).bytes)) := by
  refine ⟨hash.stack, hash.live, hash.work, ?_, ?_, ?_⟩
  · unfold accumulator hashKey
    rw [hash.accum, old.material.key, show gcmBlockValue (blockAt s.mem (wrapperStack call.cpu + 768#64)) = value from old.accum]
  · apply old.material.preserved
    intro p inside
    unfold materialFootprint at inside
    rcases inside with here | here <;> rw [workspace_slot_eq] at here
    · exact hash.frame p
        (fun h => regionSlices_disjoint _ 664 736 1432 16 call.stackAccess.valid (by decide)
          (by change 1432 + 16 ≤ 1536; decide) p ⟨here, h⟩)
        (fun h => regionSlices_disjoint _ 584 80 664 736 call.stackAccess.valid (by decide)
          (by change 664 + 736 ≤ 1536; decide) p ⟨h, here⟩)
    · exact hash.frame p
        (fun h => regionSlices_disjoint _ 1432 16 1464 16 call.stackAccess.valid (by decide)
          (by change 1464 + 16 ≤ 1536; decide) p ⟨h, here⟩)
        (fun h => regionSlices_disjoint _ 584 80 1464 16 call.stackAccess.valid (by decide)
          (by change 1464 + 16 ≤ 1536; decide) p ⟨h, here⟩)
  · intro p off
    exact (hash.frame p (outside_work call p off 1432 16 (by decide)) (outside_work call p off 584 80 (by decide))).trans
      (old.frame p off)

end Crypto.AES128GCMAD.X86_64
