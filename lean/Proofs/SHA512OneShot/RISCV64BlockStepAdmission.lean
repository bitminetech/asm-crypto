import Models.SHA512BlocksImage
import Proofs.SHA512OneShot.RISCV64CoreFeedAdmission
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute PublicFlow)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace segmentFromLoadedText forwardEven
  borrowedSegment_observed)

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

structure BlockStepMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 62#64
  even : s.pc.toNat % 2 = 0
  framesRAM : RAMWindow (s.reg 2#5) 640
  framesAligned : (s.reg 2#5).toNat % 8 = 0
  framesRead : ∀ j < 640, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true
  framesWrite : ∀ j < 640, s.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true
  hash : WordReadSpan s (s.reg 10#5) 8
  hashWrite : ∀ i < 8, s.mem.canWrite (s.reg 10#5 + wordOffset i) 8 = true
  table : WordReadSpan s (base + 1544#64) 80
  inputRAM : RAMWindow (s.reg 11#5) 128
  inputRead : ∀ j < 128, s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 j) 1 = true

private structure BlockCoreTrace (scope : BorrowScope) (s : CPU) where
  events : List (List Crypto.RISCV64.Access)
  trace : BorrowedSailTrace scope.protected s events (blockCore s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def blockStep_fromMemory {base : Addr} {s : CPU} {scope : BorrowScope} {block : Block}
    (m : BlockStepMemory base s) (ready : CoreInput (execute blockSetup s) block)
    (rights : ScopedPermissions scope s.mem) : BlockStepPlacement s := by
  let entered := execute blockSetup s
  have parts : image.take 16 ++ blockHeaderImage ++ image.drop 18 = image := by decide +kernel
  have setup : SegmentAccess blockHeaderImage blockSetup s entered :=
    segmentFromLoadedText base (image.take 16) blockHeaderImage (image.drop 18) blockSetup
      m.pc m.even (by rw [parts]; exact m.text.loaded) 1540 m.text.ram m.text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have view := blockSetup_effect s
  have mem : entered.mem = s.mem := view.2.2.2.1
  have pc : entered.pc = base + 66#64 := by
    rw [show entered.pc = _ from view.2.2.1, m.pc, BitVec.add_assoc]
    rfl
  have sameStack : entered.reg 2#5 = s.reg 2#5 := view.2.2.2.2 _ (by decide) (by decide)
  have sameHash : entered.reg 10#5 = s.reg 10#5 := view.2.2.2.2 _ (by decide) (by decide)
  have sameInput : entered.reg 11#5 = s.reg 11#5 := view.2.2.2.2 _ (by decide) (by decide)
  have text := m.text.segment setup (by decide +kernel) rfl
  have even : entered.pc.toNat % 2 = 0 := by
    rw [show entered.pc = _ from view.2.2.1]
    exact forwardEven s.pc 4 m.even (by decide)
  have foot : BlockParserFootprint base entered := by
    refine ⟨text, pc, even, sameStack.symm ▸ m.framesRAM, sameStack.symm ▸ m.framesAligned, ?_, ?_,
      sameInput.symm ▸ m.inputRAM, ?_⟩
    · rw [sameStack, mem]
      exact m.framesRead
    · rw [sameStack, mem]
      exact m.framesWrite
    · rw [sameInput, mem]
      exact m.inputRead
  have hash : WordReadSpan entered (entered.reg 10#5) 8 := by
    refine ⟨sameHash.symm ▸ m.hash.ram, sameHash.symm ▸ m.hash.aligned, ?_⟩
    rw [sameHash, mem]
    exact m.hash.read
  have table : WordReadSpan entered (base + 1544#64) 80 := by
    refine ⟨m.table.ram, m.table.aligned, ?_⟩
    rw [mem]
    exact m.table.read
  have write : ∀ i < 8, entered.mem.canWrite (entered.reg 10#5 + wordOffset i) 8 = true := by
    rw [sameHash, mem]
    exact m.hashWrite
  have allowed := rights.preserved (fun p => congrArg (fun v => v.perm p) mem)
  let core := blockCore_fromMemory foot ready allowed hash table write
  have existsTrace : Nonempty (BlockCoreTrace scope entered) := by
    obtain ⟨events, first, _, _, _⟩ := blockCore_sailTracePublic_count ready ready core core allowed allowed
      ⟨rfl, fun _ _ => rfl⟩
    exact ⟨⟨events, first⟩⟩
  let trace := (Classical.choice existsTrace).trace
  have coreText := text.native trace
  have before := blockCore_control entered block ready
  have latchPC : (blockCore entered).pc = base + 1472#64 := by rw [before.1, pc, BitVec.add_assoc]; rfl
  have latchEven : (blockCore entered).pc.toNat % 2 = 0 := by
    rw [before.1]
    exact forwardEven entered.pc 1406 even (by decide)
  have split : image.take 418 ++ blockTailImage ++ image.drop 420 = image := by decide +kernel
  have latch : SegmentAccess blockTailImage oneBlockTail (blockCore entered) (runBlock s) :=
    segmentFromLoadedText base (image.take 418) blockTailImage (image.drop 420) oneBlockTail latchPC latchEven
      (by rw [split]; exact coreText.loaded) 1540 coreText.ram coreText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  exact ⟨setup, core, latch⟩

end Crypto.SHA512OneShot.RISCV64
