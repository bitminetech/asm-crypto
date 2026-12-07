import Proofs.Ed25519PublicKey.RISCV64CallerSHAParser
import Proofs.Ed25519PublicKey.RISCV64SHAScheduleAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Reference.SHA512Block (Block)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

structure CallerSHASchedule (root compressor : CPU) where
  parser : CallerSHAParse compressor
  scheduleSetup : SegmentAccess scheduleStartImage [scheduleStartCode] (blockParsed (blockInside compressor))
    (blockScheduleStart (blockInside compressor))
  schedule : SegmentAccess scheduleIterationImage (scheduleIterations 64) (blockScheduleStart (blockInside compressor))
    (blockScheduled (blockInside compressor))
  ready : SHAScheduleMemory compressor.pc (root.reg 2#5 - 1664#64) (blockScheduleStart (blockInside compressor))
  permissions : ∀ p, (blockScheduleStart (blockInside compressor)).mem.perm p = root.mem.perm p
  readable : ∀ p n, root.mem.canRead p n = true → (blockScheduleStart (blockInside compressor)).mem.canRead p n = true
  stack : (blockScheduleStart (blockInside compressor)).reg 2#5 = root.reg 2#5 - 1664#64
  hash : (blockScheduleStart (blockInside compressor)).reg 10#5 = (root.reg 2#5 - 1664#64) + 864#64


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem publicKeySHA_scheduleMemory {s opened : CPU} (entry : CallerSHACompressorEntry s opened)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (block : Block) (input : OneBlockInput (seedCompressorEntry opened) block) :
    CallerSHASchedule s (seedCompressorEntry opened) := by
  let compressor := seedCompressorEntry opened
  let parser := blockInside compressor
  let parsed := blockParsed parser
  let begin := blockScheduleStart parser
  let frame := s.reg 2#5 - 1664#64
  have ready := publicKeySHA_parserMemory entry caller pcAligned stackRead block input
  have access := seedSHAParser_fromMemory ready.memory
  have asm := blockInside_view compressor block input
  have parserPerm (p : Addr) : parser.mem.perm p = s.mem.perm p := by
    rw [show parser.mem = _ from asm.2.1]
    change (execute (wideEnter 640) compressor).mem.perm p = _
    exact (execute_perm _ _ _).trans (entry.permissions p)
  obtain ⟨_, replay⟩ := inputBlock_borrowed (scope := publicKeyScope s) parser ready.memory.layout ready.memory.count access
    (rights.preserved parserPerm)
  have parsedText := ready.memory.text.borrowed replay
  have progress := loadWords_effect parser ready.memory.layout ready.memory.count 16 (by decide)
  have parsedPC : parsed.pc = compressor.pc + 98#64 := by
    rw [show parsed.pc = _ from progress.pc, if_pos rfl, show parser.pc = _ from ready.memory.pc, BitVec.add_assoc]
    rfl
  have parserEven := ready.memory.even
  have parsedEven : parsed.pc.toNat % 2 = 0 := by
    rw [show parsed.pc = _ from progress.pc, if_pos rfl]
    exact forwardEven parser.pc 34 parserEven (by decide)
  have split : image.take 29 ++ scheduleStartImage ++ image.drop 30 = image := by decide +kernel
  have setup : SegmentAccess scheduleStartImage [scheduleStartCode] parsed begin :=
    segmentFromLoadedText compressor.pc (image.take 29) scheduleStartImage (image.drop 30) [scheduleStartCode]
      parsedPC parsedEven (by rw [split]; exact parsedText.loaded) 1536 parsedText.ram parsedText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have text := parsedText.segment setup (by decide +kernel) rfl
  have args := scheduleStart_effect parsed
  have pc : begin.pc = compressor.pc + 102#64 := by
    rw [show begin.pc = _ from args.2.2.2.2.1, parsedPC, BitVec.add_assoc]
    rfl
  have base : parser.reg 25#5 = frame := asm.2.2.2.2.2.2.1.trans entry.frame
  have pointer : begin.reg 25#5 = frame + 128#64 := by
    rw [show begin.reg 25#5 = _ from args.1, show parsed.reg 25#5 = _ from progress.target, base]
    rfl
  have even : begin.pc.toNat % 2 = 0 := by
    rw [show begin.pc = _ from args.2.2.2.2.1]
    exact forwardEven parsed.pc 4 parsedEven (by decide)
  have mem : begin.mem = parsed.mem := args.2.2.2.2.2
  have grants : SHAScheduleMemory compressor.pc frame begin := by
    refine ⟨text, pc, even, args.2.1, pointer, ?_, ?_, ?_, ?_⟩
    · simpa only [BitVec.add_zero] using caller.stackRAM.offset (k := 0) (size := 640) (by decide) (by decide)
    · rw [← base]
      exact ready.memory.aligned
    · intro j fit
      rw [mem]
      apply SeedBorrowedTrace.keepsRead replay
      rw [show parser.mem = _ from asm.2.1]
      exact (execute_grants (wideEnter 640) compressor _ 1).2 (entry.readable _ 1 (stackRead j (by omega)))
    · intro j fit
      rw [mem]
      change parsed.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
      have keep (p : Addr) : parsed.mem.perm p = s.mem.perm p :=
        (replay.permissions p).trans (parserPerm p)
      rw [allPerm_eq_of_perm keep]
      exact (allPerm_true_iff _ _ _ _).mpr (by
        intro k small
        have zero : k = 0 := by omega
        subst k
        simpa using (allPerm_true_iff _ _ _ _).mp caller.stackWrite j (by omega))
  have keep (r : Crypto.RISCV64.Reg)
      (safe : (inputBlockOps 16).all (preservesReg r) = true) : parsed.reg r = parser.reg r := by
    have eq : execute (inputBlockOps 16) parser = parsed := inputBlock_exec parser 16
    rw [← eq]
    exact run_reg_kept r _ parser safe
  refine ⟨ready, setup, seedSHASchedule_fromMemory grants, grants, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [mem]
    exact (replay.permissions p).trans (parserPerm p)
  · intro p n allowed
    rw [mem]
    apply SeedBorrowedTrace.keepsRead replay
    rw [show parser.mem = _ from asm.2.1]
    exact (execute_grants (wideEnter 640) compressor p n).2 (entry.readable p n allowed)
  · exact args.2.2.1.trans ((keep 2#5 (by decide +kernel)).trans (asm.2.2.1.trans entry.frame))
  · exact args.2.2.2.1.trans ((keep 10#5 (by decide +kernel)).trans (asm.2.2.2.1.trans entry.hash))

end Crypto.Ed25519.PublicKey.RISCV64
