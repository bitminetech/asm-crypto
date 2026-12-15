import Proofs.Secp256k1PointMul.RISCVEntryLocal

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside disjoint_subsets)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (aligned_add)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
attribute [local irreducible] execute

def savedCPU (s : CPU) : CPU := execute saveCode s
def pointedCPU (s : CPU) : CPU := execute enterPointers (savedCPU s)
def copiedCPU (s : CPU) : CPU := execute copyInput (pointedCPU s)

def pointedEvents (s : CPU) := observations saveCode s ++ observations enterPointers (savedCPU s)

def copiedEvents (s : CPU) := pointedEvents s ++ observations copyInput (pointedCPU s)

structure Pointers (base : Addr) (s out : CPU) : Prop where
  output : out.reg 9#5 = s.reg 12#5
  scalar : out.reg 18#5 = s.reg 11#5
  point : out.reg 10#5 = s.reg 10#5
  pool : out.reg 27#5 = (tableAt base).base

theorem point_pointers {base : Addr} {s : CPU} (c : Invocation base s) :
    EntryFrame base s (pointedCPU s) (pointedEvents s) ∧
    (pointedCPU s).pc = base + 40#64 ∧ Pointers base s (pointedCPU s) ∧
    (pointedCPU s).mem = (savedCPU s).mem := by
  obtain ⟨savedFrame, savedPC, savedRegs, savedMem⟩ := save_entry c
  let old := savedCPU s
  let t := pointedCPU s
  have oldPC : old.pc = base + 28#64 := savedPC
  obtain ⟨out, exp, pool, sp, pnt, mem, pc⟩ := enter_pointers old
  have before (r : Crypto.RISCV64.Reg) (different : r ≠ 2#5) : old.reg r = s.reg r := by
    have actual : old.regs = (s.put 2#5 (s.reg 2#5 - 400#64)).regs := savedRegs
    unfold Crypto.RISCV64.CPU.reg
    rw [actual]
    change (s.put 2#5 (s.reg 2#5 - 400#64)).reg r = s.reg r
    simp only [Crypto.RISCV64.reg_put, if_neg different]
    split
    · next h => subst r; exact (Crypto.RISCV64.reg_zero s).symm
    · rfl
  have path := fragment_replay (boundary_checked base).2.1 savedPC (savedFrame.path.keeps_code c.loaded)
    (savedFrame.path.keeps_exec (c.executable .main)) (pointers_grants old)
  have f : EntryFrame base s t (pointedEvents s) :=
    savedFrame.extend path sp (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
  have next : t.pc = base + 40#64 := by
    change (execute enterPointers old).pc = _
    rw [pc, oldPC, BitVec.add_assoc]
    rfl
  refine ⟨f, next, ⟨out.trans (before _ (by decide)), exp.trans (before _ (by decide)),
    pnt.trans (before _ (by decide)), ?_⟩, mem⟩
  change (execute enterPointers old).reg 27#5 = _
  rw [pool, oldPC, BitVec.add_assoc]
  rfl

theorem copy_initial {base : Addr} {s : CPU} (c : Invocation base s) :
    EntryFrame base s (copiedCPU s) (copiedEvents s) ∧
    (copiedCPU s).pc = base + 112#64 ∧ Pointers base s (copiedCPU s) ∧
    LocalCopy s (pointedCPU s) (copiedCPU s) copyInputLayout 12 := by
  obtain ⟨prior, pc, ready, _⟩ := point_pointers c
  let t := pointedCPU s
  have src : source copyInputLayout t = input s := by
    change (⟨t.reg 10#5 + 0#64, 96⟩ : Region) = ⟨s.reg 10#5, 96⟩
    rw [ready.point, BitVec.add_zero]
  have dst : destination copyInputLayout t = regionSlice (frame s) (592 + 192) 96 := by
    exact congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base prior.stack 192).symm
  have readable : Readable t.mem (source copyInputLayout t) := by rw [src]; exact prior.keeps_read c.inputRead
  have aligned : (source copyInputLayout t).base.toNat % 8 = 0 := by rw [src]; exact c.inputAligned
  have separate : (destination copyInputLayout t).Disjoint (source copyInputLayout t) := by
    rw [src, dst]
    exact disjoint_subsets c.frameInput
      (regionSlice_inside _ 784 96 c.stackRead.valid (by change 880 ≤ 992; decide)) (fun _ h => h)
  obtain ⟨after, copied⟩ := EntryFrame.copy_local c prior copyInputLayout 12 192 (by decide) readable aligned dst
    (by decide) (by decide) separate 40 pc (boundary_checked base).2.2.1
  have regs := copied.wrote.registers
  refine ⟨after, ?_, ⟨(regs _ (by decide)).trans ready.output, (regs _ (by decide)).trans ready.scalar,
    (regs _ (by decide)).trans ready.point, (regs _ (by decide)).trans ready.pool⟩, copied⟩
  have newPC : (copiedCPU s).pc = (pointedCPU s).pc + 72#64 := copied.wrote.pc
  rw [newPC, pc, BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.PointMul.RISCV64
