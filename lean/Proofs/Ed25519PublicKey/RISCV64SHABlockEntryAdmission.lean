import Proofs.Ed25519PublicKey.RISCV64SHABlockFrameAdmission
import Proofs.Ed25519PublicKey.RISCV64CallerSHACompressor

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.blocks

set_option maxRecDepth 8192 in
theorem publicKeySHA_compressorSaveMemory {s opened : CPU} (entry : CallerSHACompressorEntry s opened)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0) :
    SHACompressorSaveMemory (seedCompressorEntry opened) := by
  let start := seedCompressorEntry opened
  let root := s.reg 2#5 - 1664#64
  have slot : savedBase start = root + BitVec.ofNat 64 640 :=
    (local_saved_base start).symm.trans (congrArg (· + 640#64) entry.frame)
  have alignment : root.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have full := caller.stackAligned
    omega
  have even : start.pc.toNat % 2 = 0 := by
    rw [show start.pc = _ from entry.pc, BitVec.sub_eq_add_neg, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    change (s.pc.toNat + 18446744073709549376) % 2 = 0
    omega
  refine ⟨entry.text, even, ?_, slot.symm ▸ caller.stackRAM.offset (k := 640) (size := 104) (by decide) (by decide), ?_⟩
  · rw [slot]
    exact aligned_add _ _ alignment (by decide)
  · change start.mem.allPerm (fun p => p.w && !p.x) (savedBase start) 104 = true
    rw [allPerm_eq_of_perm entry.permissions, slot]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp caller.stackWrite (640 + j) (by omega)

private theorem wideSave_keeps (s : CPU) (r : Crypto.RISCV64.Reg) (other : r ≠ 2#5) :
    (blockSaved s).reg r = s.reg r := by
  have shaped : (blockSaved s).regs = (s.put 2#5 (reservedStack s 640)).regs := (wideEnter_effect s 640).1
  unfold CPU.reg
  rw [shaped]
  change (s.put 2#5 (reservedStack s 640)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i z
    rw [z, Crypto.RISCV64.reg_zero]
  · rfl

private theorem blockGate_pc (s : CPU) (active : s.reg 12#5 = 1#64) :
    (execute blockGate s).pc = s.pc + 4#64 := by
  have raw : s.regs[12] = 1#64 := by simpa [CPU.reg] using active
  simp (config := {decide := true}) [blockGate, oneBlockHeader, execute, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.advance, raw]

structure SHACompressorOpen (s : CPU) where
  save : SegmentAccess blockSaveImage (wideEnter 640) s (blockSaved s)
  gate : SegmentAccess blockGateImage blockGate (blockSaved s) (blockAfterGate s)
  header : SegmentAccess blockHeaderImage blockSetup (blockAfterGate s) (blockInside s)
  text : CallerText image s.pc 1536 (blockInside s)

set_option maxRecDepth 8192 in
theorem seedCompressorOpen_fromMemory (s : CPU) (entry : SHACompressorSaveMemory s) (active : s.reg 12#5 = 1#64) :
    SHACompressorOpen s := by
  let saved := blockSaved s
  let next := blockAfterGate s
  have save := seedCompressorSave_fromMemory s entry
  have saveText := entry.text.segment save (by decide +kernel) rfl
  have pc : saved.pc = s.pc + 56#64 := wideCompressorFrame_pc s
  have even : saved.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven s.pc 56 entry.even (by decide)
  have split : image.take 14 ++ blockGateImage ++ image.drop 15 = image := by decide +kernel
  have gate : SegmentAccess blockGateImage blockGate saved next :=
    segmentFromLoadedText s.pc (image.take 14) blockGateImage (image.drop 15) blockGate
      pc even (by rw [split]; exact saveText.loaded) 1536 saveText.ram saveText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have gText := saveText.segment gate (by decide +kernel) rfl
  have advanced : next.pc = saved.pc + 4#64 :=
    blockGate_pc saved ((wideSave_keeps s 12#5 (by decide)).trans active)
  have atArgs : next.pc = s.pc + 60#64 := by rw [advanced, pc, BitVec.add_assoc]; rfl
  have argsEven : next.pc.toNat % 2 = 0 := by rw [advanced]; exact forwardEven saved.pc 4 even (by decide)
  have argsSplit : image.take 15 ++ blockHeaderImage ++ image.drop 17 = image := by decide +kernel
  have header : SegmentAccess blockHeaderImage blockSetup next (blockInside s) :=
    (blockSetup_end s) ▸ segmentFromLoadedText s.pc (image.take 15) blockHeaderImage (image.drop 17) blockSetup
      atArgs argsEven (by rw [argsSplit]; exact gText.loaded) 1536 gText.ram gText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  exact ⟨save, gate, header, gText.segment header (by decide +kernel) (blockSetup_end s).symm⟩

end Crypto.Ed25519.PublicKey.RISCV64
