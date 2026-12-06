import Proofs.Ed25519PublicKey.RISCV64SHACompressorReturnAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Block)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem publicKeySHA_oneBlockMemory {s opened : CPU} (entry : CallerSHACompressorEntry s opened)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (table : RAMWindow (s.pc - 704#64) 640)
    (tableRead : ∀ i < 80, s.mem.canRead (s.pc - 704#64 + wordOffset i) 8 = true)
    (block : Block) (input : OneBlockInput (seedCompressorEntry opened) block) :
    OneBlockPlacement (seedCompressorEntry opened) := by
  let compressor := seedCompressorEntry opened
  let parsed := blockInside compressor
  let afterRound := blockRoundsDone parsed
  let finish := blockFinished compressor
  let exit := blockBeforeReturn compressor
  let frame := s.reg 2#5 - 1664#64
  have scheduled := publicKeySHA_scheduleMemory entry caller pcAligned rights stackRead block input
  have rounds := publicKeySHA_roundMemory caller scheduled entry.pc rights pcAligned stackRead table tableRead
  have feed := publicKeySHA_feedMemory caller rounds rights stackRead
  have openBody := scheduled.parser.prelude
  have parse := seedSHAParser_fromMemory scheduled.parser.memory
  have body : BlockCorePlacement parsed :=
    ⟨parse, scheduled.scheduleSetup, scheduled.schedule, rounds.roundSetup, rounds.rounds, feed.digest⟩
  have digestText := feed.ready.text.segment feed.digest (by decide +kernel) rfl
  have ctrl := blockFinished_control compressor block input
  have pc : finish.pc = compressor.pc + 1470#64 := ctrl.1
  have even : finish.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven compressor.pc 1470 (publicKeySHA_compressorSaveMemory entry caller pcAligned).even (by decide)
  have split : image.take 417 ++ blockTailImage ++ image.drop 419 = image := by decide +kernel
  have tail : SegmentAccess blockTailImage oneBlockTail finish exit :=
    segmentFromLoadedText compressor.pc (image.take 417) blockTailImage (image.drop 419) oneBlockTail
      pc even (by rw [split]; exact digestText.loaded) 1536 digestText.ram digestText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have exitText := digestText.segment tail (by decide +kernel) rfl
  have out := oneBlockTail_effect finish ctrl.2.2.2
  have outPC : exit.pc = compressor.pc + 1476#64 := by
    rw [show exit.pc = _ from out.2.1, pc, BitVec.add_assoc]
    rfl
  have outEven : exit.pc.toNat % 2 = 0 := by
    rw [show exit.pc = _ from out.2.1]
    exact forwardEven finish.pc 6 even (by decide)
  have stack : exit.reg 2#5 = frame := (out.2.2.2 2#5 (by decide)).trans (ctrl.2.1.trans entry.frame)
  have restore : SHACompressorReturnMemory compressor.pc exit := by
    refine ⟨exitText, outPC, outEven, ?_, ?_, ?_⟩
    · rw [stack]
      exact caller.stackRAM.offset (k := 640) (size := 104) (by decide) (by decide)
    · rw [stack]
      exact aligned_add _ _ scheduled.ready.aligned (by decide)
    · intro j fit
      rw [show exit.mem = _ from out.2.2.1, stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      change (execute (feedWords 8) afterRound).mem.canRead (frame + BitVec.ofNat 64 (640 + j)) 1 = true
      exact (execute_grants (feedWords 8) afterRound _ 1).2 (feed.readable _ 1 (stackRead _ (by omega)))
  exact ⟨openBody.save, openBody.gate, openBody.header, body, tail, seedSHACompressorReturn_fromMemory restore⟩

end Crypto.Ed25519.PublicKey.RISCV64
