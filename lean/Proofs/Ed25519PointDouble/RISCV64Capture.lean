import Proofs.Ed25519PointDouble.RISCV64Dispatch

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (SnapshotDisjoint snapshotBase snapshotCode snapshotWord snapshot_effect
  snapshot_words BorrowedPhase)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside)

private theorem inputWordInside {base : Addr} (c : Invocation base) (i : Fin 16) (j : Fin 8) :
    (inputRegion c.cpu).Contains ((inputRegion c.cpu).base +
      BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.inputRAM.noWrap _ (by
    change 8 * i.val + j.val < 128
    have hi := i.isLt
    have hj := j.isLt
    omega)

theorem snapshotDisjoint {base : Addr} (c : Invocation base) :
    SnapshotDisjoint (saved c.cpu) 10#5 0 := by
  have regs := saved_regs c.cpu
  have ptr : (saved c.cpu).reg 10#5 = (inputRegion c.cpu).base := regs.2.1
  have target : snapshotBase (saved c.cpu) 0 = (slice (stackRegion c.cpu) 64 128).base := by
    simp only [snapshotBase, regs.1, BitVec.add_zero]
    change c.cpu.reg 2#5 - 496#64 = c.cpu.reg 2#5 - 560#64 + 64#64
    bv_omega
  intro i j
  rw [ptr, target]
  have win := c.stack.ram.offset (k := 64) (size := 128) (by decide) (by decide)
  exact caller_outside_delta (slice (stackRegion c.cpu) 64 128) win.noWrap _ (fun p =>
    c.stackShared _ (slice_inside c.stack.ram.noWrap (by decide : 64 + 128 ≤ 560)
      (by decide) _ p) (.inr (.inr (inputWordInside c i j))))

theorem snapshot_regs {base : Addr} (c : Invocation base) :
    (capturedCPU c.cpu).reg 2#5 = reservedStack c.cpu 384 ∧
      (capturedCPU c.cpu).reg 8#5 = (outputRegion c.cpu).base ∧
      (capturedCPU c.cpu).pc = base + 126#64 := by
  have snap := snapshot_effect (saved c.cpu) 10#5 (by decide) 0 16 (by decide) (snapshotDisjoint c)
  have regs := saved_regs c.cpu
  refine ⟨(snap.preserved 2#5 (by decide)).trans regs.1,
    (snap.preserved 8#5 (by decide)).trans regs.2.2.1, ?_⟩
  change (execute (snapshotCode 10#5 0 16) (saved c.cpu)).pc = _
  rw [snap.pc, regs.2.2.2, c.entry, BitVec.add_assoc]
  rfl

theorem snapshot_original {base : Addr} (c : Invocation base) (i : Fin 16) :
    (capturedCPU c.cpu).mem.read64 (reservedStack c.cpu 384 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.mem.read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  have regs := saved_regs c.cpu
  have snap := snapshot_words (saved c.cpu) 10#5 (by decide) 0 (snapshotDisjoint c) i
  unfold snapshotBase snapshotWord at snap
  simp only [regs.1, regs.2.1, BitVec.add_zero] at snap
  refine snap.trans (read64_eq_of_cells _ ?_)
  intro j
  obtain ⟨_, path⟩ := saved_path c
  have input := inputWordInside c i j
  apply path.keepsUnwritable
  apply Bool.eq_false_iff.mpr
  intro h
  rcases c.permissions.write _ h with stk | out
  · exact c.stackShared _ stk (.inr (.inr input))
  · exact c.outputShared _ out (.inr (.inr input))

end Crypto.Ed25519.PointDouble.RISCV64
