import Proofs.SHA512Blocks.RISCV64FrameAdmission

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute savedBase aligned_add dataEvents)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace segmentFromLoadedText forwardEven
  borrowedSegment_observed)
open Crypto.SHA512OneShot.RISCV64 (LoopMemory LoopInputs LoopPlacement WordReadSpan loopPlacement_fromMemory
  runBlocks_progress runBlocks_sailTracePublic blockGate_effect)

private abbrev image := Image.RISCV64

structure NativeMemory (s : CPU) (n : Nat) : Prop where
  text : CallerText image s.pc 1540 s
  even : s.pc.toNat % 2 = 0
  frameRAM : RAMWindow (localBase s) 752
  frameAligned : (localBase s).toNat % 8 = 0
  frameRead : ∀ j < 752, s.mem.canRead (localBase s + BitVec.ofNat 64 j) 1 = true
  scheduleWrite : ∀ j < 640, s.mem.canWrite (localBase s + BitVec.ofNat 64 j) 1 = true
  saveWrite : s.mem.canWrite (savedBase s) 104 = true
  hash : WordReadSpan s (s.reg 10#5) 8
  hashWrite : ∀ i < 8, s.mem.canWrite (s.reg 10#5 + wordOffset i) 8 = true
  table : WordReadSpan s (s.pc + 1544#64) 80
  sourceRAM : RAMWindow (s.reg 11#5) (128 * n)
  sourceRead : ∀ j < 128 * n, s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 j) 1 = true
  countRAM : RAMWindow (s.reg 12#5) 8
  countAligned : (s.reg 12#5).toNat % 8 = 0
  countRead : s.mem.canRead (s.reg 12#5) 8 = true

private theorem saveFootprint (s : CPU) (n : Nat) (m : NativeMemory s n) :
    SHACompressorSaveMemory s := by
  have address : savedBase s = localBase s + 640#64 := (local_saved_base s).symm
  refine ⟨m.text, m.even, ?_, ?_, m.saveWrite⟩
  · rw [address]
    exact aligned_add _ _ m.frameAligned (by decide)
  · rw [address]
    exact m.frameRAM.offset (k := 640) (size := 104) (by decide) (by decide)

private structure MachinePath (scope : BorrowScope) (s out : CPU) where
  events : List (List Access)
  exec : BorrowedSailTrace scope.protected s events out

private theorem countPointer (s : CPU) : (saved s).reg 12#5 = s.reg 12#5 := by
  change (saved s).regs[12] = s.regs[12]
  rw [show (saved s).regs = _ from (wideEnter_effect s 640).1]
  change (s.put 2#5 (localBase s)).reg 12#5 = s.reg 12#5
  simp

private theorem countedPC (s : CPU) : (counted s).pc = s.pc + 58#64 := by
  unfold counted
  rw [countLoad_effect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    show (saved s).pc = _ from wideCompressorFrame_pc s, BitVec.add_assoc]
  rfl

private theorem gatedPC (s : CPU) :
    (gated s).pc = s.pc + (if (counted s).reg 12#5 = 0#64 then 1478#64 else 62#64) := by
  unfold gated
  rw [blockGate_effect, Crypto.RISCV64.pc_advance, countedPC, BitVec.add_assoc]
  split <;> rfl

set_option maxRecDepth 8192 in
private theorem countAdmission {s : CPU} {scope : BorrowScope} {n : Nat} (m : NativeMemory s n)
    (path : MachinePath scope s (saved s)) :
    SegmentAccess countLoadImage [countLoad] (saved s) (counted s) := by
  have text := m.text.native path.exec
  have pc : (saved s).pc = s.pc + 56#64 := wideCompressorFrame_pc s
  have even : (saved s).pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven s.pc 56 m.even (by decide)
  have parts : image.take 14 ++ countLoadImage ++ image.drop 15 = image := by decide +kernel
  have event : dataEvents [countLoad] (saved s) = [.read (s.reg 12#5) .double] := by
    change [Access.read ((saved s).reg 12#5 + 0#64) .double] = _
    rw [BitVec.add_zero, countPointer]
  have right (a : Access) (h : a ∈ dataEvents [countLoad] (saved s)) :
      a.permitted (saved s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [event, List.mem_singleton] at h
    subst a
    simpa only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq] using
      And.intro (And.intro m.countAligned (path.exec.keepsRead _ 8 m.countRead)) m.countRAM
  exact segmentFromLoadedText s.pc (image.take 14) countLoadImage (image.drop 15) [countLoad]
    pc even (by rw [parts]; exact text.loaded) 1540 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (right a h).1) (fun a h => (right a h).2)

set_option maxRecDepth 8192 in
private theorem gateAdmission {s : CPU} {scope : BorrowScope} {n : Nat} (m : NativeMemory s n)
    (path : MachinePath scope s (counted s)) :
    SegmentAccess blockGateImage blockGate (counted s) (gated s) := by
  have text := m.text.native path.exec
  have even : (counted s).pc.toNat % 2 = 0 := by
    rw [countedPC]
    exact forwardEven s.pc 58 m.even (by decide)
  have parts : image.take 15 ++ blockGateImage ++ image.drop 16 = image := by decide +kernel
  exact segmentFromLoadedText s.pc (image.take 15) blockGateImage (image.drop 16) blockGate
    (countedPC s) even (by rw [parts]; exact text.loaded) 1540 text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 8192 in
private theorem loopFootprint {s : CPU} {scope : BorrowScope} {args : Arguments}
    (m : NativeMemory s (argumentBlocks args).length) (a : Operands s args)
    (active : args.count ≠ 0#64) (path : MachinePath scope s (gated s)) :
    LoopMemory s.pc (gated s) (argumentBlocks args).length := by
  have pc : (gated s).pc = s.pc + 62#64 := by
    rw [gatedPC, counted_value s a.countApart, a.count, if_neg active]
  have sp := afterGate_stack s
  have hash := afterGate_hash s
  have source := gated_register s 11#5 (by decide) (by decide)
  have even : (gated s).pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven s.pc 62 m.even (by decide)
  have write (p : Addr) (n : Nat) : (gated s).mem.canWrite p n = s.mem.canWrite p n :=
    allPerm_eq_of_perm path.exec.permissions _ _ _
  refine ⟨m.text.native path.exec, pc, even, sp.symm ▸ m.frameRAM.prefix (by decide), sp.symm ▸ m.frameAligned,
    ?_, ?_, ?_, ?_, ?_, source.symm ▸ m.sourceRAM, ?_⟩
  · intro j h
    rw [sp]
    exact path.exec.keepsRead _ 1 (m.frameRead j (by omega))
  · intro j h
    rw [sp, write]
    exact m.scheduleWrite j h
  · refine ⟨hash.symm ▸ m.hash.ram, hash.symm ▸ m.hash.aligned, ?_⟩
    intro j h
    rw [hash]
    exact path.exec.keepsRead _ 8 (m.hash.read j h)
  · intro j h
    rw [hash, write]
    exact m.hashWrite j h
  · exact ⟨m.table.ram, m.table.aligned, fun j h => path.exec.keepsRead _ 8 (m.table.read j h)⟩
  · intro j h
    rw [source]
    exact path.exec.keepsRead _ 1 (m.sourceRead j h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
noncomputable def native_fromMemory {s : CPU} {scope : BorrowScope} {args : Arguments}
    (m : NativeMemory s (argumentBlocks args).length) (a : Operands s args)
    (rights : ScopedPermissions scope s.mem) : NativePlacement s (argumentBlocks args).length := by
  let blocks := argumentBlocks args
  let n := blocks.length
  have length : n = args.count.toNat := Crypto.Reference.SHA512Blocks.readBlocks_length _ _
  have fit : n < 2 ^ 64 := length.symm ▸ args.count.isLt
  let enter := seedCompressorSave_fromMemory s (saveFootprint s n m)
  have savePath := borrowedSegment_observed enter (by decide +kernel) (by decide +kernel) blockSave_decode rights
  let load := countAdmission m ⟨_, savePath⟩
  have readPath := borrowedSegment_observed load (by decide +kernel) (by decide +kernel) count_decode
    (rights.preserved savePath.permissions)
  have beforeGate := savePath.append readPath
  let gate := gateAdmission m ⟨_, beforeGate⟩
  have gatePath := borrowedSegment_observed gate (by decide +kernel) (by decide +kernel) blockGate_decode
    (rights.preserved beforeGate.permissions)
  have frontPath := beforeGate.append gatePath
  have input := admitted_inputs a
  have count := admitted_count a
  have atLoop := rights.preserved frontPath.permissions
  have placed : LoopPlacement n (gated s) := by
    by_cases zero : args.count = 0#64
    · have empty : n = 0 := by simp [length, zero]
      rw [empty]
      trivial
    · exact loopPlacement_fromMemory blocks (gated s) input (loopFootprint m a zero ⟨_, frontPath⟩) atLoop fit count
  have existsTrace : Nonempty (MachinePath scope (gated s) (computed s n)) := by
    obtain ⟨events, native, _, _, _⟩ := runBlocks_sailTracePublic blocks blocks rfl placed placed input input atLoop atLoop
      ⟨rfl, fun _ _ => rfl⟩
    exact ⟨⟨events, native⟩⟩
  let after := (Classical.choice existsTrace).exec
  have main := frontPath.append after
  have ctl := runBlocks_progress blocks (gated s) input fit count
  have outPC : (computed s n).pc = s.pc + 1478#64 := by
    by_cases zero : args.count = 0#64
    · have empty : n = 0 := by simp [length, zero]
      simp only [computed, empty, Crypto.SHA512OneShot.RISCV64.runBlocks_zero]
      rw [gatedPC, counted_value s a.countApart, a.count, if_pos zero]
    · have active : n ≠ 0 := by
        intro h
        apply zero
        apply BitVec.eq_of_toNat_eq
        exact length.symm.trans h
      rw [show (computed s n).pc = _ from ctl.exit active, gatedPC,
        counted_value s a.countApart, a.count, if_neg zero, BitVec.add_assoc]
      rfl
  have outSP : (computed s n).reg 2#5 = localBase s := ctl.stack.trans (afterGate_stack s)
  have text := m.text.native main
  have split : image.take 420 ++ statusWriteImage ++ image.drop 421 = image := by decide +kernel
  let write : SegmentAccess statusWriteImage [statusWrite] (computed s n) (positioned s n) :=
    segmentFromLoadedText s.pc (image.take 420) statusWriteImage (image.drop 421) [statusWrite] outPC
      (by rw [outPC]; exact forwardEven s.pc 1478 m.even (by decide))
      (by rw [split]; exact text.loaded) 1540 text.ram text.exec (by decide +kernel)
      (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have writePath := borrowedSegment_observed write (by decide +kernel) (by decide +kernel) status_decode
    (rights.preserved main.permissions)
  have final := main.append writePath
  have endPC : (positioned s n).pc = s.pc + 1480#64 := by
    unfold positioned
    rw [statusWrite_effect, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, outPC, BitVec.add_assoc]
    rfl
  have endSP : (positioned s n).reg 2#5 = localBase s := by
    unfold positioned
    rw [statusWrite_effect, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      if_neg (by decide), if_neg (by decide)]
    exact outSP
  let finish : SHACompressorReturnMemory s.pc (positioned s n) := by
    refine ⟨m.text.native final, endPC, ?_, ?_, ?_, ?_⟩
    · rw [endPC]
      exact forwardEven s.pc 1480 m.even (by decide)
    · rw [endSP]
      exact m.frameRAM.offset (k := 640) (size := 104) (by decide) (by decide)
    · rw [endSP]
      exact aligned_add _ _ m.frameAligned (by decide)
    · intro j h
      rw [endSP, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
      exact final.keepsRead _ 1 (m.frameRead _ (by omega))
  exact ⟨enter, load, gate, placed, write, seedSHACompressorReturn_fromMemory finish⟩

end Crypto.SHA512Blocks.RISCV64
