import Proofs.Ed25519PublicKey.ARM64CallerSHABlock
import Proofs.SHA512Block.ARM64SeedFinalOutside

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem digestSeparation (root : Word) (i : Fin 8) (j : Fin 8) :
    64 ≤ (root - 752#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (root - 288#64)).toNat := by
  rw [inStack root 752 752 (by decide), inStack root 288 1216 (by decide)]
  unfold wordOffset
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 1216#64 = BitVec.ofNat 64 1216 from rfl,
    shifted_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega : 752 + (8 * i.val + j.val) < 2^64),
    Nat.mod_eq_of_lt (by decide : 1216 < 2^64)]
  rw [Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega :
    2^64 - 1216 + (752 + (8 * i.val + j.val)) < 2^64)]
  omega

private theorem digestInitMemory (s : Arm64.State) :
    (runDecoded digestInitialize s).mem = s.mem ∧
    (runDecoded digestInitialize s).readReg64 .x10 = 0#64 := ⟨rfl, rfl⟩

structure CallerSHADigestStage (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  body : FinalBodyPlacement (base + 832#64 + expandHashOffset windows + 384#64)
    (finalStarted (callerSHAFinalState windows s))
  context : (finalEmitStart (finalStarted (callerSHAFinalState windows s))).readReg64 .x19 = s.sp - 752#64
  destination : (finalEmitStart (finalStarted (callerSHAFinalState windows s))).readReg64 .x20 = s.sp - 288#64

set_option maxRecDepth 8192 in
theorem publicKey_shaDigestStage {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (final : CallerSHAFinalEntry windows base s)
    (padding : CallerSHAPadded windows base s) (block : CallerSHABlockStage windows base s) :
    CallerSHADigestStage windows base s := by
  let finalizer := callerSHAFinalState windows s
  let start := finalStarted finalizer
  let mm := finalEmitStart start
  have args := finalStart_effect finalizer final.frame
  have pointers := finalEmitStart_pointers start padding.padding block.operands
  have ctx : mm.readReg64 .x19 = s.sp - 752#64 := pointers.1.trans block.context
  have dst : mm.readReg64 .x20 = s.sp - 288#64 := pointers.2.trans (args.2.1.trans final.destination)
  obtain ⟨native, _⟩ := oneBlock_replays _ (callerSHABlock windows s) block.operands block.entry block.text block.running
  have through : LinkedPath s (finalBlockReturned start) := block.path.trans (blockLinked native)
  have init := digestInitMemory (finalBlockReturned start)
  have grant : DigestOutputGrant mm := by
    refine ⟨init.2, ?_, ?_, ?_⟩
    · intro i
      rw [show mm.mem = _ from init.1, ctx]
      exact (stackWords call through 752 (8 * i.val) (by decide) (by have := i.isLt; omega)).1
    · intro i
      rw [show mm.mem = _ from init.1, dst]
      exact (stackWords call through 288 (8 * i.val) (by decide) (by have := i.isLt; omega)).2
    · intro i j
      rw [ctx, dst]
      exact digestSeparation s.sp i j
  exact ⟨⟨padding.padding, block.operands, block.text, grant⟩, ctx, dst⟩

end Crypto.Ed25519.PublicKey.ARM64
