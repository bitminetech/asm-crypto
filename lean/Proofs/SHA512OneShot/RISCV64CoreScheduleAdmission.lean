import Models.SHA512BlocksImage
import Proofs.Ed25519PublicKey.RISCV64SHAScheduleAdmission
import Proofs.Ed25519PublicKey.RISCV64SharedSHAFrame
import Proofs.SHA512OneShot.RISCV64BlockLoopSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute execute_perm)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText SHAParserMemory SHAScheduleMemory seedSHAParser_fromMemory
  seedSHASchedule_fromMemory segmentFromLoadedText forwardEven inputBlock_exec)

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

structure BlockParserFootprint (base : Addr) (s : CPU) : Prop where
  code : CallerText image base 1540 s
  pc : s.pc = base + 66#64
  even : s.pc.toNat % 2 = 0
  stackRAM : RAMWindow (s.reg 2#5) 640
  stackAligned : (s.reg 2#5).toNat % 8 = 0
  stackRead : ∀ j < 640, s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true
  stackWrite : ∀ j < 640, s.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true
  sourceRAM : RAMWindow (s.reg 11#5) 128
  sourceRead : ∀ j < 128, s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 j) 1 = true

structure ScheduleStages (base : Addr) (s : CPU) where
  parse : SegmentAccess inputLoopImage (inputBlockOps 16) s (blockParsed s)
  setup : SegmentAccess scheduleStartImage [scheduleStartCode] (blockParsed s) (blockScheduleStart s)
  schedule : SegmentAccess scheduleIterationImage (scheduleIterations 64) (blockScheduleStart s) (blockScheduled s)
  ready : SHAScheduleMemory base (s.reg 2#5) (blockScheduleStart s)
  permissions : ∀ p, (blockScheduleStart s).mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → (blockScheduleStart s).mem.canRead p n = true
  stack : (blockScheduleStart s).reg 2#5 = s.reg 2#5
  hash : (blockScheduleStart s).reg 10#5 = s.reg 10#5
  source : (blockScheduleStart s).reg 11#5 = s.reg 11#5 + 128#64

private structure SeedReplayCertificate (scope : BorrowScope) (s out : CPU) where
  events : List (List Crypto.RISCV64.Access)
  trace : SeedBorrowedTrace scope.protected s events out

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
noncomputable def schedule_fromMemory {base : Addr} {s : CPU} {scope : BorrowScope} (foot : BlockParserFootprint base s)
    (scopeReady : ScopedPermissions scope s.mem) {block : Block} (core : CoreInput s block) :
    ScheduleStages base s := by
  let parsed := blockParsed s
  let begin := blockScheduleStart s
  have parser : SHAParserMemory base s := by
    refine ⟨foot.code, foot.pc, foot.even, core.counter, core.layout, core.stack.symm ▸ foot.stackAligned,
      foot.sourceRAM, ?_, foot.sourceRead, ?_⟩
    · rw [core.stack]
      exact foot.stackRAM.prefix (by decide)
    · rw [core.stack]
      exact fun j h => foot.stackWrite j (by omega)
  have access := seedSHAParser_fromMemory parser
  have trace : Nonempty (SeedReplayCertificate scope s (blockParsed s)) := by
    obtain ⟨events, replay⟩ := inputBlock_borrowed (scope := scope) s core.layout core.counter access scopeReady
    exact ⟨⟨events, replay⟩⟩
  let cert := Classical.choice trace
  let replay := cert.trace
  have parsedText := foot.code.borrowed replay
  have progress := loadWords_effect s core.layout core.counter 16 (by decide)
  have parsedPC : parsed.pc = base + 100#64 := by
    rw [show parsed.pc = _ from progress.pc, if_pos rfl, foot.pc, BitVec.add_assoc]
    rfl
  have parsedEven : parsed.pc.toNat % 2 = 0 := by
    rw [show parsed.pc = _ from progress.pc, if_pos rfl]
    exact forwardEven s.pc 34 foot.even (by decide)
  have split : image.take 30 ++ scheduleStartImage ++ image.drop 31 = image := by decide +kernel
  have setup : SegmentAccess scheduleStartImage [scheduleStartCode] parsed begin :=
    segmentFromLoadedText base (image.take 30) scheduleStartImage (image.drop 31) [scheduleStartCode]
      parsedPC parsedEven (by rw [split]; exact parsedText.loaded) 1540 parsedText.ram parsedText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have text := parsedText.segment setup (by decide +kernel) rfl
  have args := scheduleStart_effect parsed
  have pc : begin.pc = base + 104#64 := by
    rw [show begin.pc = _ from args.2.2.2.2.1, parsedPC, BitVec.add_assoc]
    rfl
  have target : begin.reg 25#5 = s.reg 2#5 + 128#64 := by
    rw [show begin.reg 25#5 = _ from args.1, show parsed.reg 25#5 = _ from progress.target, core.stack]
    rfl
  have even : begin.pc.toNat % 2 = 0 := by
    rw [show begin.pc = _ from args.2.2.2.2.1]
    exact forwardEven parsed.pc 4 parsedEven (by decide)
  have mem : begin.mem = parsed.mem := args.2.2.2.2.2
  have permissions (p : Addr) : begin.mem.perm p = s.mem.perm p := by rw [mem]; exact replay.permissions p
  have readable (p : Addr) (n : Nat) (ok : s.mem.canRead p n = true) : begin.mem.canRead p n = true := by
    rw [mem]
    exact Crypto.Ed25519.PublicKey.RISCV64.SeedBorrowedTrace.keepsRead replay p n ok
  have frame (j : Nat) (h : j < 640) : begin.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 j) 1 = true := by
    unfold Arm64.Memory.canWrite
    rw [allPerm_eq_of_perm permissions]
    exact foot.stackWrite j h
  let grants : SHAScheduleMemory base (s.reg 2#5) begin :=
    ⟨text, pc, even, args.2.1, target, foot.stackRAM, foot.stackAligned,
      fun j h => readable _ 1 (foot.stackRead j h), frame⟩
  have keep (r : Crypto.RISCV64.Reg) (safe : (inputBlockOps 16).all (preservesReg r) = true) :
      parsed.reg r = s.reg r := by
    rw [show parsed = _ from (inputBlock_exec s 16).symm]
    exact run_reg_kept r _ s safe
  have source : begin.reg 11#5 = s.reg 11#5 + 128#64 := by
    have unchanged : (scheduleStartCode.step parsed).reg 11#5 = parsed.reg 11#5 :=
      run_reg_kept 11#5 [scheduleStartCode] parsed (by decide +kernel)
    exact unchanged.trans progress.source
  exact ⟨access, setup, seedSHASchedule_fromMemory grants, grants, permissions, readable,
    args.2.2.1.trans (keep 2#5 (by decide +kernel)), args.2.2.2.1.trans (keep 10#5 (by decide +kernel)), source⟩

end Crypto.SHA512OneShot.RISCV64
