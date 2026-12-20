import Proofs.BlsFastAggregateVerifyCached.RISCVPrepare
import Proofs.BlsAggregateKeys.Memory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsCoreVerifyPoint.RISCV64 (block block_effect prefix_facts)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsAggregateKeys (install)

theorem copy_working (s : CPU) (count : s.reg 7#5 = 6#64) :
    Working s (block .one s) (s.reg 18#5) := by
  have h := prefix_facts .one s count 6 le_rfl
  constructor <;> exact h.frame _ (by decide) (by decide) (by decide) (by decide)

def initX (s : CPU) := block .one (execute startX s)

theorem initX_effect (s : CPU)
    (sv : (copiedRegion (s.pc+16822#64) 6).Valid)
    (dv : (copiedRegion (s.reg 2#5+0#64) 6).Valid)
    (sep : (copiedRegion (s.reg 2#5+0#64) 6).Disjoint (copiedRegion (s.pc+16822#64) 6)) :
    let t := initX s
    t.mem = copyWords s.mem (s.reg 2#5+0#64) (s.pc+16822#64) 6 ∧
    t.pc = s.pc + 38#64 ∧ Working s t (s.reg 11#5 + s.reg 5#5) := by
  obtain ⟨g,src⟩ := startX_effect s
  have h := block_effect .one _ g.count (by rw [src];exact sv)
    (by rw [g.ptr];exact dv) (by rw [g.ptr,src];exact sep)
  refine ⟨?_,?_,g.toWorking.trans (copy_working _ g.count)⟩
  · rw [initX,h.mem,src,g.mem,g.ptr]
    rfl
  · rw [initX,h.pc,g.pc,BitVec.add_assoc];rfl

def initY (s : CPU) := block .one (execute startY s)

theorem initY_effect (s : CPU)
    (sv : (copiedRegion (s.pc+16784#64) 6).Valid)
    (dv : (copiedRegion (s.reg 2#5+48#64) 6).Valid)
    (sep : (copiedRegion (s.reg 2#5+48#64) 6).Disjoint (copiedRegion (s.pc+16784#64) 6)) :
    let t := initY s
    t.mem = copyWords s.mem (s.reg 2#5+48#64) (s.pc+16784#64) 6 ∧
    t.pc = s.pc + 36#64 ∧ Working s t (s.reg 18#5) := by
  obtain ⟨g,src⟩ := startY_effect s
  have h := block_effect .one _ g.count (by rw [src];exact sv)
    (by rw [g.ptr];exact dv) (by rw [g.ptr,src];exact sep)
  refine ⟨?_,?_,g.toWorking.trans (copy_working _ g.count)⟩
  · rw [initY,h.mem,src,g.mem,g.ptr]
    rfl
  · rw [initY,h.pc,g.pc,BitVec.add_assoc];rfl
def prepared (s : CPU) := initZ (initY (initX s))

structure InitSpace (sp one : BitVec 64) : Prop where
  valid : (copiedRegion one 6).Valid
  first : (copiedRegion sp 6).Valid
  second : (copiedRegion (sp + 48#64) 6).Valid
  x : (copiedRegion sp 6).Disjoint (copiedRegion one 6)
  y : (copiedRegion (sp + 48#64) 6).Disjoint (copiedRegion one 6)


theorem prepare_effect (s : CPU) (base : Addr) (pc : s.pc = base + 74#64)
    (g : InitSpace (s.reg 2#5) (base + 16896#64)) :
    let t := prepared s
    t.mem = install s.mem (s.reg 2#5) (base + 16896#64) ∧
    t.pc = base + 166#64 ∧ Working s t (s.reg 11#5 + s.reg 5#5) := by
  have lit : s.pc + 16822#64 = base + 16896#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mx,px,x⟩ := initX_effect s (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).pc + 16784#64 = base + 16896#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,py,y⟩ := initY_effect _ (by rw [mid];exact g.valid)
    (by rw [x.stack];exact g.second) (by rw [mid,x.stack];exact g.y)
  obtain ⟨mz,pz,z⟩ := initZ_effect (initY (initX s))
  refine ⟨?_,?_,(x.trans y).trans z⟩
  · rw [prepared,mz,my,mx,mid,lit,y.stack,x.stack,BitVec.add_zero]
    rfl
  · rw [prepared,pz,py,px,pc]
    simp only [BitVec.add_assoc]
    rfl

#print axioms copy_working
#print axioms initX_effect
#print axioms initY_effect
#print axioms prepare_effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64
