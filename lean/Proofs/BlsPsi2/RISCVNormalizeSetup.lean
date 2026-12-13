import Proofs.BlsPsi2.RISCVAfterNeg

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsPsi2.RISCVScalar (step_addi)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp12Conjugate (copiedRegion)

def normalCPU (s : CPU) := runDecoded normalizeArgs s
def zeroCPU (s : CPU) := runDecoded zeroArgs s

def lowZ (s : CPU) := regionSlice (pointArea s) 192 48
def highZ (s : CPU) := regionSlice (pointArea s) 240 48

theorem lowZ_valid {base : Addr} (c : Invocation base) : (lowZ c.cpu).Valid :=
  regionSlice_valid _ _ _ c.point.extent (by change 192+48 ≤ 288; decide)

theorem highZ_valid {base : Addr} (c : Invocation base) : (highZ c.cpu).Valid :=
  regionSlice_valid _ _ _ c.point.extent (by change 240+48 ≤ 288; decide)

theorem lowZ_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (lowZ c.cpu).Contains p → (pointArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.point.extent (by change 192+48 ≤ 288; decide) p

theorem highZ_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (highZ c.cpu).Contains p → (pointArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.point.extent (by change 240+48 ≤ 288; decide) p

structure NormalArguments (s t : CPU) : Prop where
  pc : t.pc = s.pc+18#64
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  count : t.reg 12 = 6#64
  mask : t.reg 15 = s.reg 15
  source : t.reg 14 = s.pc+26736#64
  output : t.reg 13 = s.reg 9+192#64

set_option maxRecDepth 15000 in
theorem normal_arguments (s : CPU) : NormalArguments s (normalCPU s) := by
  constructor <;>
    simp (config := {decide := true}) only [normalCPU,normalizeArgs, runDecoded,List.foldl_cons,List.foldl_nil,
      upper_effect,step_addi,immediate_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
      if_pos,if_neg,BitVec.add_assoc] <;> rfl

structure ZeroArguments (s t : CPU) : Prop where
  pc : t.pc = s.pc+4#64
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  count : t.reg 12 = 6#64
  dest : t.reg 13 = s.reg 13
  status : t.reg 10 = 0#64

set_option maxRecDepth 15000 in
theorem zero_arguments (s : CPU) : ZeroArguments s (zeroCPU s) := by
  constructor <;>
    simp (config := {decide := true}) only [zeroCPU,zeroArgs,runDecoded,List.foldl_cons,List.foldl_nil,
      immediate_effect,reg_put,reg_advance,pc_put,pc_advance,memory_put,memory_advance,
      if_pos,if_neg,BitVec.add_assoc] <;> rfl

structure BeforeNormal {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base+160#64
  point : s.reg 9 = c.cpu.reg 10
  stack : s.reg 2 = c.cpu.reg 2-304#64
  mask : s.reg 15 = finiteMask (finite c.cpu)
  ctx : Context c s

theorem normal_ready {base : Addr} {c : Invocation base} {s : CPU} (b : BeforeSelect c true s) :
    BeforeNormal c (selectedCPU true s) := by
  have entry := select_entry b
  obtain ⟨_,selected,ctx⟩ := select_stage b
  exact ⟨selected.pc.trans (by rw [if_pos rfl,entry.pc,BitVec.add_assoc]; rfl),
    selected.point.trans entry.point,selected.stack.trans entry.stack,selected.mask.trans entry.mask,ctx⟩

end Crypto.BlsPsi2.RISCV64
