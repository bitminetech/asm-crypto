import Proofs.KzgExtendedCells.RISCVBridge
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.RISCV64.SailPort

open Crypto.Kzg.Fft (Represents cells values)
open Crypto.Kzg.RootsOfUnity (Prefix)

def source (s : CPU) := values (coeff s) s.mem 4096

structure Prepared (base : Addr) (s u : CPU) : Prop where
  stable : Stable base s u
  copies : Copies s u
  pc : u.pc = base + 76#64
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  data : Represents (cells (poly s) u.mem) (padded (source s))
  roots : Prefix u.mem (table s).base 8192 8192

variable {base : Addr} {s u : CPU} {c : Invocation base s} {env : Environment base s}
    {before trace : Trace}

    {m n : Machine} {start : CPU} (f : FirstCall c env before m start)
    (r : RootsRun c env before m start trace n u)

private theorem pad_special (v : CPU) (j : Nat) :
    (repeatPad j v).reg 3#5 = v.reg 3#5 ∧ (repeatPad j v).reg 4#5 = v.reg 4#5 := by
  induction j generalizing v with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [repeatPad,(ih (padOut v)).1,(ih (padOut v)).2]
    simp (config := {decide := true}) [padOut,paddedStep,CPU.reg,CPU.put]

private theorem rootRegs (base : Addr) (s : CPU) :
    (rootEntry base s).reg 9#5 = (filled s).reg 9#5 ∧
    (rootEntry base s).reg 18#5 = (filled s).reg 18#5 ∧
    (rootEntry base s).reg 19#5 = (filled s).reg 19#5 ∧
    (rootEntry base s).reg 3#5 = s.reg 3#5 ∧
    (rootEntry base s).reg 4#5 = s.reg 4#5 := by
  have reg (a : Reg) : (rootEntry base s).reg a =
      ((rootsReady base (filled s)).put 1#5 (base + 76#64)).reg a := by
    unfold rootEntry rootsEntry CPU.reg
    rfl
  simp (config := {decide := true}) [reg,rootsReady,reg_put]
  rw [filled_eq,(pad_special _ _).1,(pad_special _ _).2]
  simp (config := {decide := true}) [saved,reg_put,(entered_frame_matches s).1,Crypto.HMACSHA256.RISCV64.enteredFrame_reg]

include r f in
theorem RootsRun.prepared : Prepared base s u := by
  have regs := rootRegs base s
  have copies : Copies s u :=
    ⟨(r.result.saved ⟨2,by decide⟩).trans (regs.1.trans c.pad.copies.vals),
     (r.result.saved ⟨3,by decide⟩).trans (regs.2.1.trans c.pad.copies.roots),
     (r.result.saved ⟨4,by decide⟩).trans (regs.2.2.1.trans c.pad.copies.dst)⟩
  have stack := r.result.stack.trans c.root_entry_stack
  have keep (p : Addr) (h : (scope base s).protected p) (off : ¬(rootScope base s).exclusive p) :
      u.mem.cells p = (filled s).mem.cells p :=
    (r.kept p h off).trans (f.agreement.memory p h).symm
  refine ⟨⟨stack,r.result.globalPointer.trans regs.2.2.2.1,r.result.threadPointer.trans regs.2.2.2.2,?_,?_,
    fun a hit ok => r.permission a hit (f.permission a hit ok)⟩,copies,r.result.pc.trans c.root_edge.2,stack,?_,?_⟩
  · intro p h
    refine (keep p (.inr (.inl (c.saves_inside p h))) ?_).trans (c.pad.hold p h)
    rintro (area|dest)
    · rw [roots_frame c.root_entry_stack] at area
      exact regionSlices_disjoint (frame s) 0 480 480 112 c.frame_valid (by decide)
        (by change 480 + 112 ≤ 592; decide) p ⟨area,h⟩
    · exact c.stackTable p ⟨c.saves_inside p h,c.root_table ▸ dest⟩
  · intro p h
    refine (keep p (.inl h) ?_).trans (c.pad.fixed p h)
    rintro (area|dest)
    · exact c.stackFixed p (c.root_inside p area) h
    · exact c.tableFixed p (c.root_table ▸ dest) h
  · apply same_array c.polyValid rfl (c.pad.result.finish c.canonicalInput.rep)
    intro p h
    refine keep p (.inr (.inr (.inr (.inl h)))) ?_
    rintro (area|dest)
    · exact c.stackPoly p ⟨c.root_inside p area,h⟩
    · exact c.tablePoly p ⟨c.root_table ▸ dest,h⟩
  · have powers := r.result.value
    rw [c.root_entry_destination] at powers
    exact powers

end Crypto.Kzg.ExtendedCells.RISCV64
