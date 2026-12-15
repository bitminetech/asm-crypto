import Proofs.Secp256k1PointMul.RISCVEntryCopy

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset
  regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
attribute [local irreducible] execute

def zeroX (s : CPU) := execute (zeroCoordinate 0) (copiedCPU s)
def oneY (s : CPU) := execute copyOne (zeroX s)
def zeroZ (s : CPU) := execute (zeroCoordinate 64) (oneY s)
def entered (s : CPU) := execute seedIndex (zeroZ s)

def zeroXEvents (s : CPU) := copiedEvents s ++ observations (zeroCoordinate 0) (copiedCPU s)
def oneYEvents (s : CPU) := zeroXEvents s ++ observations copyOne (zeroX s)
def zeroZEvents (s : CPU) := oneYEvents s ++ observations (zeroCoordinate 64) (oneY s)
def entryEvents (s : CPU) := zeroZEvents s ++ observations seedIndex (zeroZ s)

theorem zero_initial_x {base : Addr} {s : CPU} (c : Invocation base s) :
    EntryFrame base s (zeroX s) (zeroXEvents s) ∧
    (zeroX s).pc = base + 120#64 ∧ Pointers base s (zeroX s) ∧
    (zeroX s).regs = (copiedCPU s).regs ∧
    (zeroX s).mem = writeWords (copiedCPU s).mem ((copiedCPU s).reg 2#5) (fun _ => 0#64) 4 ∧
    ∀ p, ¬(regionSlice (frame s) 592 32).Contains p → (zeroX s).mem.cells p = (copiedCPU s).mem.cells p := by
  obtain ⟨prior, pc, refs, _⟩ := copy_initial c
  obtain ⟨next, regs, advanced, mem, kept⟩ := EntryFrame.zero_local c prior 0 (by decide) (by decide)
    112 pc (boundary_checked base).2.2.2.1
  have registers : (zeroX s).regs = (copiedCPU s).regs := regs
  have same (r : Reg) : (zeroX s).reg r = (copiedCPU s).reg r := by simp only [Crypto.RISCV64.CPU.reg, registers]
  refine ⟨next, ?_, ⟨(same _).trans refs.output, (same _).trans refs.scalar,
    (same _).trans refs.point, (same _).trans refs.pool⟩, registers, ?_, kept⟩
  · change (execute (zeroCoordinate 0) (copiedCPU s)).pc = _
    rw [advanced, pc, BitVec.add_assoc]
    rfl
  · simpa only [BitVec.add_zero] using mem

theorem copy_initial_y {base : Addr} {s : CPU} (c : Invocation base s) :
    EntryFrame base s (oneY s) (oneYEvents s) ∧
    (oneY s).pc = base + 144#64 ∧ Pointers base s (oneY s) ∧
    LocalCopy s (zeroX s) (oneY s) copyOneLayout 4 := by
  obtain ⟨prior, pc, refs, _, _, _⟩ := zero_initial_x c
  let t := zeroX s
  have src : source copyOneLayout t = regionSlice (tableAt base) 40 96 := by
    unfold source regionSlice
    rw [show t.reg copyOneLayout.fromReg = (tableAt base).base from refs.pool]
    rfl
  have dst : destination copyOneLayout t = regionSlice (frame s) (592 + 32) 96 := by
    exact congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base prior.stack 32).symm
  have table := prior.keeps_read c.table
  have readable : Readable t.mem (source copyOneLayout t) := by
    rw [src]
    exact ⟨regionSlice_valid _ _ _ table.valid (by change 136 ≤ 304; decide),
      fun p h => table.read p (regionSlice_inside _ _ _ table.valid (by change 136 ≤ 304; decide) p h)⟩
  have aligned : (source copyOneLayout t).base.toNat % 8 = 0 := by
    rw [src]
    exact aligned_add _ _ c.tableAligned (by decide : (40#64 : Addr).toNat % 8 = 0)
  have separate : (destination copyOneLayout t).Disjoint (source copyOneLayout t) := by
    rw [src, dst]
    exact disjoint_subsets c.frameTable
      (regionSlice_inside _ 624 96 c.stackRead.valid (by change 720 ≤ 992; decide))
      (regionSlice_inside _ 40 96 table.valid (by change 136 ≤ 304; decide))
  obtain ⟨after, copied⟩ := EntryFrame.copy_local c prior copyOneLayout 4 32 (by decide) readable aligned dst
    (by decide) (by decide) separate 120 pc (boundary_checked base).2.2.2.2.1
  have regs := copied.wrote.registers
  refine ⟨after, ?_, ⟨(regs _ (by decide)).trans refs.output, (regs _ (by decide)).trans refs.scalar,
    (regs _ (by decide)).trans refs.point, (regs _ (by decide)).trans refs.pool⟩, copied⟩
  have newPC : (oneY s).pc = (zeroX s).pc + 24#64 := copied.wrote.pc
  rw [newPC, pc, BitVec.add_assoc]
  rfl

theorem zero_initial_z {base : Addr} {s : CPU} (c : Invocation base s) :
    EntryFrame base s (zeroZ s) (zeroZEvents s) ∧
    (zeroZ s).pc = base + 152#64 ∧ Pointers base s (zeroZ s) ∧
    (zeroZ s).regs = (oneY s).regs ∧
    (zeroZ s).mem = writeWords (oneY s).mem ((oneY s).reg 2#5 + 64#64) (fun _ => 0#64) 4 ∧
    ∀ p, ¬(regionSlice (frame s) 656 32).Contains p → (zeroZ s).mem.cells p = (oneY s).mem.cells p := by
  obtain ⟨prior, pc, refs, _⟩ := copy_initial_y c
  obtain ⟨next, regs, advanced, mem, kept⟩ := EntryFrame.zero_local c prior 64 (by decide) (by decide)
    144 pc (boundary_checked base).2.2.2.2.2.1
  have reg : (zeroZ s).regs = (oneY s).regs := regs
  have same (r : Reg) : (zeroZ s).reg r = (oneY s).reg r := by simp only [Crypto.RISCV64.CPU.reg, reg]
  refine ⟨next, ?_, ⟨(same _).trans refs.output, (same _).trans refs.scalar,
    (same _).trans refs.point, (same _).trans refs.pool⟩, regs, mem, kept⟩
  have newPC : (zeroZ s).pc = (oneY s).pc + 8#64 := advanced
  rw [newPC, pc, BitVec.add_assoc]
  rfl

theorem entered_boundary {base : Addr} {s : CPU} (c : Invocation base s) :
    EntryFrame base s (entered s) (entryEvents s) ∧
    (entered s).pc = base + 156#64 ∧ (entered s).reg 19#5 = 255#64 ∧ Pointers base s (entered s) ∧
    (entered s).mem = (zeroZ s).mem := by
  obtain ⟨prior, pc, ready, _, _, _⟩ := zero_initial_z c
  have step := fragment_replay (boundary_checked base).2.2.2.2.2.2.1 pc
    (prior.path.keeps_code c.loaded) (prior.path.keeps_exec (c.executable .main)) (seed_grants (zeroZ s))
  have effect : entered s = ((zeroZ s).advance 4).put 19#5 255#64 := seed_effect _
  have same (r : Reg) (different : r ≠ 19#5) : (entered s).reg r = (zeroZ s).reg r := by
    rw [effect, Crypto.RISCV64.reg_put, if_neg different, Crypto.RISCV64.reg_advance]
    split
    · next h => subst r; exact (Crypto.RISCV64.reg_zero _).symm
    · rfl
  have memory : (entered s).mem = (zeroZ s).mem := by rw [effect]; rfl
  refine ⟨prior.extend step (same _ (by decide)) (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) memory),
    ?_, ?_, ⟨(same _ (by decide)).trans ready.output, (same _ (by decide)).trans ready.scalar,
      (same _ (by decide)).trans ready.point, (same _ (by decide)).trans ready.pool⟩, memory⟩
  · rw [effect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc]
    rfl
  · rw [effect]
    simp

end Crypto.Secp256k1.PointMul.RISCV64
