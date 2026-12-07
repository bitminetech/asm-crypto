import Proofs.SHA512OneShot.ARM64BlockLoopResult

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Reference.SHA512Block (Word Block compress)
open Crypto.SHA512Block.ARM64

private theorem blockKeeps (s : Arm64.State) : RegisterFrame nativeSaved s (runBlock s) := by
  exact ((decoded_register_frame nativeSaved blockSetup s (by decide +kernel)).trans (compressor_keeps _)).trans
    (decoded_register_frame nativeSaved blockLatch _ (by decide +kernel))

theorem runBlocks_keepsRegisters (s : Arm64.State) (n : Nat) :
    RegisterFrame nativeSaved s (runBlocks n s) := by
  induction n generalizing s with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih => exact (blockKeeps s).trans (ih _)

structure LoopFrame (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  hash : hashAddress out = hashAddress s
  outside : ∀ p, 640 ≤ (p - s.sp).toNat → 64 ≤ (p - hashAddress s).toNat →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem runBlocks_frame (blocks : List Block) (s : Arm64.State) (ready : LoopInputs blocks s)
    (count : s.readReg64 .x2 = BitVec.ofNat 64 blocks.length) :
    LoopFrame s (runBlocks blocks.length s) := by
  induction blocks generalizing s with
  | nil => exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := ready
    let b := runDecoded blockSetup s
    have setup : b.sp = s.sp ∧ hashAddress b = hashAddress s ∧ b.mem = s.mem := by
      rw [show b = _ from blockSetup_effect s]
      exact ⟨rfl, rfl, rfl⟩
    have original : b.readReg64 .x2 = s.readReg64 .x2 := by
      rw [show b = _ from blockSetup_effect s]
      rfl
    have number : s.readReg64 .x2 = BitVec.ofNat 64 rest.length + 1#64 := by
      simpa only [List.length_cons, BitVec.ofNat_add] using count
    have middle := compressorDigest_control b first.compressor
    have latch := blockLatch_effect (compressorDigest b) _ (middle.blocks.trans (original.trans number))
    have sp : (runBlock s).sp = s.sp := latch.stack.trans (middle.stack.trans setup.1)
    have hash : hashAddress (runBlock s) = hashAddress s := latch.hash.trans (middle.context.trans setup.2.1)
    have continued := ih (runBlock s) tail latch.count
    refine ⟨continued.stack.trans sp, continued.hash.trans hash, ?_⟩
    intro p away hashAway
    have outside := continued.outside p (by rw [sp]; exact away) (by rw [hash]; exact hashAway)
    have preserved := middle.preserved p (by rw [setup.1]; exact away) (by rw [setup.2.1]; exact hashAway)
    have halted : (runBlock s).mem = (compressorDigest b).mem := latch.memory
    exact outside.trans ((congrArg (fun m => m.cells p) halted).trans
      (preserved.trans (congrArg (fun m => m.cells p) setup.2.2)))

theorem runBlocks_status (blocks : List Block) (s : Arm64.State)
    (ready : LoopInputs blocks s) (count : s.readReg64 .x2 = BitVec.ofNat 64 blocks.length) :
    (runBlocks blocks.length s).status = s.status := by
  induction blocks generalizing s with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := ready
    let b := runDecoded blockSetup s
    have setup : b.status = s.status := by rw [show b = _ from blockSetup_effect s]; rfl
    have original : b.readReg64 .x2 = s.readReg64 .x2 := by
      rw [show b = _ from blockSetup_effect s]
      rfl
    have number : s.readReg64 .x2 = BitVec.ofNat 64 rest.length + 1#64 := by
      simpa only [List.length_cons, BitVec.ofNat_add] using count
    have middle := compressorDigest_control b first.compressor
    have latch := blockLatch_effect (compressorDigest b) _ (middle.blocks.trans (original.trans number))
    exact (ih (runBlock s) tail latch.count).trans (latch.status.trans (middle.status.trans setup))

end Crypto.SHA512OneShot.ARM64
