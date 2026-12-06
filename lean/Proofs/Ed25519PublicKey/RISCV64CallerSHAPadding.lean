import Proofs.Ed25519PublicKey.RISCV64SHALengthReverseAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

private theorem little_exact (s : CPU) : seedFinalLengthLittle s = runLengthStores (seedFinalLengthStart s) 8 := rfl
private theorem reverse_exact (s : CPU) : seedFinalReverseStart s = execute lengthReverseSetup (seedFinalLengthLittle s) := rfl
attribute [local irreducible] runLengthStores runSeedZeroPad runLengthReverse seedFinalLengthLittle seedFinalReverseStart seedFinalLengthStart seedFinalChooseLength execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem seedFinalReverse_fromLength {base : Addr} {s : CPU} (length : CallerSHALengthPreparation base s) :
    Part lengthReverseSetupImage lengthReverseSetup (seedFinalLengthLittle s) ∧
      SHALengthReverseMemory base (seedFinalReverseStart s) := by
  let start := seedFinalLengthStart s
  let little := seedFinalLengthLittle s
  let reverse := seedFinalReverseStart s
  have loop := length.loop
  have before : CallerText finalImage base 310 little := by
    rw [show little = _ from little_exact s]
    exact seedLengthLoop_keepsText loop 8 (by decide)
  have written := runLengthStores_effect start loop.hi loop.lo loop.index 8 (by decide)
  have ls : little = runLengthStores start 8 := little_exact s
  have rs : reverse = execute lengthReverseSetup little := reverse_exact s
  have littlePC : little.pc = start.pc + 24#64 :=
    (congrArg CPU.pc ls).trans written.pc
  have pc : little.pc = base + 164#64 := by rw [littlePC, loop.pc, BitVec.add_assoc]; rfl
  have even : little.pc.toNat % 2 = 0 := by rw [littlePC]; exact forwardEven start.pc 24 loop.even (by decide)
  have split : finalImage.take 55 ++ lengthReverseSetupImage ++ finalImage.drop 57 = finalImage := by decide +kernel
  have dispatch : Part lengthReverseSetupImage lengthReverseSetup little :=
    segmentFromLoadedText base (finalImage.take 55) lengthReverseSetupImage (finalImage.drop 57)
      lengthReverseSetup pc even (by rw [split]; exact before.loaded) 310 before.ram before.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have after : CallerText finalImage base 310 reverse := by
    rw [show reverse = _ from reverse_exact s]
    exact before.segment dispatch (by decide +kernel) rfl
  have shape := reverseSetup_view little
  have readyPC : reverse.pc = little.pc + 6#64 := (congrArg CPU.pc rs).trans shape.2.2.2.1
  have pointer : reverse.reg 28#5 = start.reg 28#5 :=
    ((congrArg (fun u : CPU => u.reg 28#5) rs).trans shape.2.1).trans
      ((congrArg (· + 112#64) ((congrArg (fun u : CPU => u.reg 18#5) ls).trans
        (written.buffer.trans length.prelude.shape.buffer))).trans
        length.prelude.shape.pointer.symm)
  have memory : reverse.mem = little.mem := (congrArg CPU.mem rs).trans shape.2.2.1
  refine ⟨dispatch, ⟨after, ?_, ?_, (congrArg (fun u : CPU => u.reg 7#5) rs).trans shape.1, pointer.symm ▸ loop.slots, ?_, ?_⟩⟩
  · rw [readyPC, pc, BitVec.add_assoc]
    rfl
  · rw [readyPC]
    exact forwardEven little.pc 6 even (by decide)
  · intro j fit
    rw [memory, pointer, show little = _ from little_exact s]
    exact lengthLoop_keepsRead start 8 _ (loop.readable j fit)
  · intro j fit
    rw [memory, pointer, show little = _ from little_exact s, lengthLoop_keepsWrite]
    exact loop.writable j fit

set_option maxRecDepth 8192 in
theorem publicKeySHA_paddingPlacement (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalizer : CallerText finalImage (s.pc - 2560#64) 310 s) :
    SeedFinalPlacement (seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)))) := by
  have entry := publicKeySHA_finalPrefixMemory s seed call geometry rights bytes update stackRead finalizer
  have pad := publicKeySHA_zeroPadMemory s seed call geometry rights bytes update stackRead finalizer
  have length := publicKeySHA_lengthPreparation s seed call geometry rights bytes update stackRead finalizer
  have reverse := seedFinalReverse_fromLength length
  exact ⟨seedFinalPrefix_fromMemory entry, seedZeroPad_fromMemory pad, length.prelude.chosen, length.prelude.setup,
    seedLengthLoop_fromMemory length.loop, reverse.1, seedLengthReverse_fromMemory reverse.2⟩

end Crypto.Ed25519.PublicKey.RISCV64
