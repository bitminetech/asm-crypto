import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalStack

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion stackAllocation)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

structure CallerSHAFinalLayout (s opened : CPU) : Prop where
  table : seedCompressorTable opened = (literalRegion .rvLinux s.pc .roundConstants).base
  before : localBase opened = (stackAllocation .rvLinux (s.reg 2#5)).base
  buffer : seedBuffer opened = (stackAllocation .rvLinux (s.reg 2#5)).base + 936#64
  tableOutside : ∀ i < 640, outsideFrame opened (seedCompressorTable opened + BitVec.ofNat 64 i)
  tableImmutable : ∀ i < 640, 128 ≤ (seedCompressorTable opened + BitVec.ofNat 64 i - seedBuffer opened).toNat

private theorem tableStackGap (s : CPU) (caller : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (j : Nat) (fit : j < 640) (offset width : Nat) (within : offset + width ≤ 1664) :
    width ≤ (((literalRegion .rvLinux s.pc .roundConstants).base + BitVec.ofNat 64 j) -
      ((stackAllocation .rvLinux (s.reg 2#5)).base + BitVec.ofNat 64 offset)).toNat := by
  let pool := literalRegion .rvLinux s.pc .roundConstants
  let frame := stackAllocation .rvLinux (s.reg 2#5)
  let p := pool.base + BitVec.ofNat 64 j
  let start := frame.base + BitVec.ofNat 64 offset
  let distance := (p - start).toNat
  have here := caller_region_contains_offset pool (caller.literalExtent .roundConstants) j fit
  change width ≤ distance
  by_contra! close
  have inside : offset + distance < frame.bytes := by change offset + distance < 1664; omega
  have addr : frame.base + BitVec.ofNat 64 (offset + distance) = p := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact address_reconstruct start p
  have clash := caller_region_contains_offset frame caller.stackValid _ inside
  rw [addr] at clash
  exact caller.literalStack .roundConstants p ⟨here, clash⟩

set_option maxRecDepth 8192 in
theorem publicKeySHA_finalLayout (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    let sha := expandSeedHashEntry (publicKeyExpandEntry s)
    SeedFinalStack (seedWrapperFinalEntry sha) ∧
      CallerSHAFinalLayout s (seedFinalizeEntered (seedWrapperFinalEntry sha)) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  have init : SeedInitInput (seedWrapperInitEntry sha) :=
    (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have inputs := publicKeySHA_updateInputs s seed call geometry rights bytes
  have shape := seedWrapper_finalGeometry sha init inputs.1 inputs.2
  have view : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have stack : sha.reg 2#5 = (s.reg 2#5 - 1664#64) + 1184#64 :=
    view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = (s.reg 2#5 - 1664#64) + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have dst : sha.reg 11#5 = seedWrapperContext sha + 496#64 := by
    rw [view.dest, show (expandSave expand).reg 10#5 = _ from enter_keeps expand 64 10#5 (by decide),
      show expand.reg 10#5 = _ from (publicKeyExpand_callArgs s).2.1, ctx, reservedStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have before : localBase opened = (stackAllocation .rvLinux (s.reg 2#5)).base := by
    rw [show localBase opened = _ from shape.localStack, ctx]
    exact BitVec.add_sub_cancel _ _
  have buffer : seedBuffer opened = (stackAllocation .rvLinux (s.reg 2#5)).base + 936#64 := by
    rw [seedBuffer, show opened.reg 10#5 = _ from shape.ctx, ctx, BitVec.add_assoc]
    rfl
  have table : seedCompressorTable opened = (literalRegion .rvLinux s.pc .roundConstants).base := by
    rw [seedCompressorTable, show opened.pc = _ from shape.pc, wrapperPc s seed view]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨seedWrapper_finalStack sha shape dst (publicKeySHA_pcEven s seed call geometry bytes),
    ⟨table, before, buffer, ?_, ?_⟩⟩
  · intro i fit
    rw [outsideFrame, before, table]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      tableStackGap s geometry i fit 0 752 (by decide)
  · intro i fit
    rw [buffer, table]
    exact tableStackGap s geometry i fit 936 128 (by decide)

end Crypto.Ed25519.PublicKey.RISCV64
