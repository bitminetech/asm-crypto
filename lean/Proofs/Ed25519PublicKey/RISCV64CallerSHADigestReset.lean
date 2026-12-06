import Proofs.Ed25519PublicKey.RISCV64CallerSHAOneBlock

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (seedBlock)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

structure CallerSHADigestReset (s opened : CPU) where
  compressor : OneBlockPlacement (seedCompressorEntry opened)
  reset : Part digestResetImage digestReset (seedCompressorReturn opened)
  text : CallerText image (s.pc - 2560#64) 310 (seedDigestEntry opened)
  pc : (seedDigestEntry opened).pc = s.pc - 2560#64 + 234#64
  ctx : (seedDigestEntry opened).reg 8#5 = (s.reg 2#5 - 1664#64) + 864#64
  output : (seedDigestEntry opened).reg 9#5 = (seedCompressorEntry opened).reg 9#5
  index : (seedDigestEntry opened).reg 5#5 = 0#64
  permissions : ∀ p, (seedDigestEntry opened).mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → (seedDigestEntry opened).mem.canRead p n = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem publicKeySHA_digestResetMemory {s opened : CPU} {seed : Vector UInt8 32}
    (entry : CallerSHACompressorEntry s opened) (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (table : RAMWindow (s.pc - 704#64) 640)
    (tableRead : ∀ i < 80, s.mem.canRead (s.pc - 704#64 + wordOffset i) 8 = true)
    (seedInput : SeedFinalizeInput opened seed) :
    CallerSHADigestReset s opened := by
  let first := seedCompressorEntry opened
  let last := seedCompressorReturn opened
  let ready := seedDigestEntry opened
  let base := s.pc - 2560#64
  let block := seedBlock seed
  have input := seedCompressor_ready opened seed seedInput
  have compress := publicKeySHA_oneBlockMemory entry caller pcAligned rights stackRead table tableRead block input
  obtain ⟨_, ran⟩ := runOneBlock_borrowed (scope := publicKeyScope s) first block input compress
    (rights.preserved entry.permissions)
  have before := entry.finalText.borrowed ran
  have result := runOneBlock_result first block input
  have setup := enterSeedCompressor_effect (seedFinalPrepared opened)
  have delta : first.reg 1#5 = first.pc - 88#64 := by
    rw [show first.reg 1#5 = _ from setup.returns, show first.pc = _ from setup.pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pc : last.pc = base + 232#64 := by
    rw [show last.pc = _ from result.returns, delta, show first.pc = _ from entry.pc]
    simp only [base, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have even : last.pc.toNat % 2 = 0 := result.returns.symm ▸ input.returnEven
  have split : image.take 76 ++ digestResetImage ++ image.drop 77 = image := by decide +kernel
  have access : Part digestResetImage digestReset last :=
    segmentFromLoadedText base (image.take 76) digestResetImage (image.drop 77) digestReset
      pc even (by rw [split]; exact before.loaded) 310 before.ram before.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have view := digestReset_effect last
  have text := before.segment access (by decide +kernel) rfl
  have same : first.reg 8#5 = first.reg 10#5 := setup.preservedContext.trans setup.context.symm
  refine ⟨compress, access, text, ?_, view.context.trans ((result.saved ⟨1, by decide⟩).trans (same.trans entry.hash)),
    view.destination.trans (result.saved ⟨2, by decide⟩), view.index, ?_, ?_⟩
  · rw [show ready.pc = _ from view.pc, pc, BitVec.add_assoc]
    rfl
  · intro p
    rw [show ready.mem = _ from view.memory]
    exact (ran.permissions p).trans (entry.permissions p)
  · intro p n share
    rw [show ready.mem = _ from view.memory]
    exact SeedBorrowedTrace.keepsRead ran p n (entry.readable p n share)

end Crypto.Ed25519.PublicKey.RISCV64
