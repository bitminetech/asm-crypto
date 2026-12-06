import Proofs.SHA512OneShot.RISCV64BlockLoopAdmission
import Proofs.SHA512OneShot.RISCV64CompressorResult
import Proofs.Ed25519PublicKey.RISCV64SHACompressorReturnAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (execute savedBase aligned_add)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace segmentFromLoadedText forwardEven
  borrowedSegment_observed SHACompressorSaveMemory seedCompressorSave_fromMemory
  SHACompressorReturnMemory seedSHACompressorReturn_fromMemory)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

structure CompressorMemory (s : CPU) (n : Nat) : Prop where
  text : CallerText image s.pc 1536 s
  even : s.pc.toNat % 2 = 0
  frameRAM : RAMWindow (localBase s) 752
  frameAligned : (localBase s).toNat % 8 = 0
  frameRead : ∀ j < 752, s.mem.canRead (localBase s + BitVec.ofNat 64 j) 1 = true
  scheduleWrite : ∀ j < 640, s.mem.canWrite (localBase s + BitVec.ofNat 64 j) 1 = true
  saveWrite : s.mem.canWrite (savedBase s) 104 = true
  hash : WordReadSpan s (s.reg 10#5) 8
  hashWrite : ∀ i < 8, s.mem.canWrite (s.reg 10#5 + wordOffset i) 8 = true
  table : WordReadSpan s (s.pc + 1536#64) 80
  sourceRAM : RAMWindow (s.reg 11#5) (128 * n)
  sourceRead : ∀ j < 128 * n, s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 j) 1 = true

private theorem savedReg (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (blockSaved s).reg r = s.reg r := by
  have stored : (blockSaved s).regs = (s.put 2#5 (localBase s)).regs := (wideEnter_effect s 640).1
  unfold CPU.reg
  rw [stored]
  change (s.put 2#5 (localBase s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem saveFootprint (s : CPU) (n : Nat) (m : CompressorMemory s n) :
    SHACompressorSaveMemory s := by
  have address : savedBase s = localBase s + 640#64 := (local_saved_base s).symm
  refine ⟨m.text, m.even, ?_, ?_, m.saveWrite⟩
  · rw [address]
    exact aligned_add _ _ m.frameAligned (by decide)
  · rw [address]
    exact m.frameRAM.offset (k := 640) (size := 104) (by decide) (by decide)

def compressorGatePlacement (s : CPU) (n : Nat) (m : CompressorMemory s n)
    (save : SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s)) :
    SegmentAccess blockGateImage blockGate (blockSaved s) (blockAfterGate s) := by
  have loaded := m.text.segment save (by decide +kernel) rfl
  have pc : (blockSaved s).pc = s.pc + 56#64 := wideCompressorFrame_pc s
  have even : (blockSaved s).pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven s.pc 56 m.even (by decide)
  have split : image.take 14 ++ blockGateImage ++ image.drop 15 = image := by decide +kernel
  exact segmentFromLoadedText s.pc (image.take 14) blockGateImage (image.drop 15) blockGate pc even
    (by rw [split]; exact loaded.loaded) 1536 loaded.ram loaded.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

private structure MachinePath (scope : BorrowScope) (s out : CPU) where
  events : List (List Crypto.RISCV64.Access)
  exec : BorrowedSailTrace scope.protected s events out

set_option maxRecDepth 8192 in
private theorem afterGatePlacement (s : CPU) {scope : BorrowScope}
    (entry : SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s))
    (gate : SegmentAccess blockGateImage blockGate (blockSaved s) (blockAfterGate s))
    (rights : ScopedPermissions scope s.mem) :
    Nonempty (MachinePath scope s (blockAfterGate s)) := by
  have saved := borrowedSegment_observed entry (by decide +kernel) (by decide +kernel) blockSave_decode rights
  have found := borrowedSegment_observed gate (by decide +kernel) (by decide +kernel) blockGate_decode
    (rights.preserved saved.permissions)
  exact ⟨⟨_, saved.append found⟩⟩

set_option maxRecDepth 8192 in
private theorem loopFootprint (s : CPU) (blocks : List Block) {scope : BorrowScope}
    (m : CompressorMemory s blocks.length) (operands : CompressorInput s blocks)
    (path : MachinePath scope s (blockAfterGate s)) :
    LoopMemory s.pc (blockAfterGate s) blocks.length := by
  let entered := blockAfterGate s
  have active : (blockSaved s).reg 12#5 ≠ 0#64 := by
    rw [savedReg s 12#5 (by decide), operands.count]
    intro zero
    have size := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt operands.fit] at size
    exact operands.nonempty (List.length_eq_zero_iff.mp size)
  have pc : entered.pc = s.pc + 60#64 := by
    unfold entered blockAfterGate
    rw [blockGate_effect, if_neg active, Crypto.RISCV64.pc_advance, show (blockSaved s).pc = _ from wideCompressorFrame_pc s, BitVec.add_assoc]
    rfl
  have reg (r : Reg) (other : r ≠ 2#5) : entered.reg r = s.reg r := by
    unfold entered blockAfterGate
    rw [blockGate_effect, Crypto.RISCV64.reg_advance]
    exact savedReg s r other
  have sp : entered.reg 2#5 = localBase s := by
    unfold entered blockAfterGate
    rw [blockGate_effect, Crypto.RISCV64.reg_advance]
    unfold CPU.reg
    rw [show (blockSaved s).regs = _ from (wideEnter_effect s 640).1]
    change (s.put 2#5 (localBase s)).reg 2#5 = localBase s
    simp
  have hash := reg 10#5 (by decide)
  have source := reg 11#5 (by decide)
  have even : entered.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven s.pc 60 m.even (by decide)
  have write (p : Addr) (n : Nat) : entered.mem.canWrite p n = s.mem.canWrite p n :=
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
noncomputable def compressor_fromMemory (s : CPU) (blocks : List Block) {scope : BorrowScope}
    (m : CompressorMemory s blocks.length) (operands : CompressorInput s blocks)
    (rights : ScopedPermissions scope s.mem) : CompressorPlacement blocks.length s := by
  let entered := blockAfterGate s
  let out := compressorEnd blocks.length s
  let entry := seedCompressorSave_fromMemory s (saveFootprint s blocks.length m)
  let gate := compressorGatePlacement s blocks.length m entry
  let path := Classical.choice (afterGatePlacement s entry gate rights)
  have foot := loopFootprint s blocks m operands path
  have input := compressorOperands s blocks operands
  have loop := deriveLoopInputs entered blocks input operands.fit
  have atLoop := rights.preserved path.exec.permissions
  have placed := loopPlacement_fromMemory blocks entered loop foot atLoop operands.fit input.count
  have existsTrace : Nonempty (MachinePath scope entered out) := by
    obtain ⟨events, native, _, _, _⟩ := runBlocks_sailTracePublic blocks blocks rfl placed placed loop loop atLoop atLoop
      ⟨rfl, fun _ _ => rfl⟩
    exact ⟨⟨events, native⟩⟩
  let after := (Classical.choice existsTrace).exec
  let full := path.exec.append after
  have control := runBlocks_progress blocks entered loop operands.fit input.count
  have pc : out.pc = s.pc + 1476#64 := by
    rw [show out.pc = _ from control.exit (fun h => operands.nonempty (List.length_eq_zero_iff.mp h)),
      foot.pc, BitVec.add_assoc]
    rfl
  have sp : out.reg 2#5 = localBase s := by
    have stack : entered.reg 2#5 = localBase s := by
      unfold entered blockAfterGate
      rw [blockGate_effect, Crypto.RISCV64.reg_advance]
      unfold CPU.reg
      rw [show (blockSaved s).regs = _ from (wideEnter_effect s 640).1]
      change (s.put 2#5 (localBase s)).reg 2#5 = localBase s
      simp
    exact control.stack.trans stack
  have finish : SHACompressorReturnMemory s.pc out := by
    refine ⟨m.text.native full, pc, ?_, ?_, ?_, ?_⟩
    · rw [pc]
      exact forwardEven s.pc 1476 m.even (by decide)
    · rw [sp]
      exact m.frameRAM.offset (k := 640) (size := 104) (by decide) (by decide)
    · rw [sp]
      exact aligned_add _ _ m.frameAligned (by decide)
    · intro j fit
      rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
      exact full.keepsRead _ 1 (m.frameRead _ (by omega))
  exact ⟨entry, gate, placed, seedSHACompressorReturn_fromMemory finish⟩

end Crypto.SHA512OneShot.RISCV64
