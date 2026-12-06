import Proofs.Ed25519PublicKey.RISCV64SHAUpdateTextFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private abbrev wrapperImage := Crypto.SHA512SeedImage.RISCV64.entry

set_option maxRecDepth 8192 in
theorem seedWrapperFinalArgs_fromText (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s))
    (updateInput : SeedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry s)))
    (updateSaved : SeedUpdateSaved (seedWrapperUpdateEntry s))
    (text : CallerText wrapperImage s.pc 88 (seedWrapperUpdateReturn s)) (even : s.pc.toNat % 2 = 0) :
    SegmentAccess seedWrapperFinalImage seedWrapperFinal (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s) := by
  let ready := seedWrapperUpdateReturn s
  have pc : ready.pc = s.pc + 46#64 :=
    (seedUpdateCall_result _ updateInput updateSaved).returns.trans (updateLink s inv)
  have align : ready.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven s.pc 46 even (by decide)
  have split : wrapperImage.take 21 ++ seedWrapperFinalImage ++ wrapperImage.drop 24 = wrapperImage := by
    decide +kernel
  exact segmentFromLoadedText s.pc (wrapperImage.take 21) seedWrapperFinalImage (wrapperImage.drop 24)
    seedWrapperFinal pc align (by rw [split]; exact text.loaded) 88 text.ram text.exec (by decide +kernel)
    (by unfold Crypto.RISCV64.SailPort.ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

end Crypto.Ed25519.PublicKey.RISCV64
