import Proofs.Ed25519PublicKey.RISCV64SHAFinalConstants

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem publicKeySHA_finalInput (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (updateText : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalText : CallerText finalImage (s.pc - 2560#64) 310 s)
    (words : ∀ i : Fin 80, s.mem.read64 ((literalRegion .rvLinux s.pc .roundConstants).base + wordOffset i.val) =
      Crypto.Reference.SHA512Block.roundConstant i) :
    let final := seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s))
    SeedFinalizeInput (seedFinalizeEntered final) seed ∧ SeedFinalizeSaved final := by
  let sha := expandSeedHashEntry (publicKeyExpandEntry s)
  let final := seedWrapperFinalEntry sha
  let opened := seedFinalizeEntered final
  have init := (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have input := publicKeySHA_updateInputs s seed call geometry rights bytes
  have shape := seedWrapper_finalGeometry sha init input.1 input.2
  have layout := publicKeySHA_finalLayout s seed call geometry rights bytes
  have data := publicKeySHA_finalSeedData s seed call geometry rights bytes
  have constants := publicKeySHA_finalEnteredConstantWords s seed call geometry rights bytes updateText stackRead finalText words
  have even : opened.pc.toNat % 2 = 0 := by
    rw [show opened.pc = _ from shape.pc]
    exact forwardEven sha.pc 412 (publicKeySHA_pcEven s seed call geometry bytes) (by decide)
  exact ⟨⟨data.1, data.2.1, data.2.2, even, layout.1.inputDisjoint, layout.1.hashDisjoint,
      layout.2.tableOutside, layout.2.tableImmutable, constants, layout.1.outputDisjoint⟩, layout.1.recover⟩

end Crypto.Ed25519.PublicKey.RISCV64
