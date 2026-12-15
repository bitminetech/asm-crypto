import Proofs.BlsAggregateKeys.RISCVZero

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12Conjugate (copiedRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def prepared (s : CPU) := initZ (initY (initX s))

structure InitSpace (sp one : BitVec 64) : Prop where
  valid : (copiedRegion one 6).Valid
  first : (copiedRegion sp 6).Valid
  second : (copiedRegion (sp + 48#64) 6).Valid
  x : (copiedRegion sp 6).Disjoint (copiedRegion one 6)
  y : (copiedRegion (sp + 48#64) 6).Disjoint (copiedRegion one 6)

theorem prepare_effect (s : CPU) (base : BitVec 64) (pc : s.pc = base + 44#64)
    (g : InitSpace (s.reg 2#5) (base + 24208#64)) :
    let t := prepared s
    t.mem = install s.mem (s.reg 2#5) (base + 24208#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = base + 134#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 + s.reg 9#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  have lit : s.pc + 24164#64 = base + 24208#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mx,sx,px,ox,kx,nx⟩ := initX_effect s (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).pc + 24128#64 = base + 24208#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,sy,py,oy,ky,ny⟩ := initY_effect (initX s) (by rw [mid];exact g.valid)
    (by rw [sx];exact g.second) (by rw [mid,sx];exact g.y)
  obtain ⟨mz,sz,pz,oz,kz,nz⟩ := initZ_effect (initY (initX s))
  refine ⟨?_,sz.trans (sy.trans sx),?_,oz.trans (oy.trans ox),kz.trans (ky.trans kx),
    nz.trans (ny.trans nx)⟩
  · rw [prepared,mz,my,mx,sy,sx,mid,lit,BitVec.add_zero];rfl
  · rw [prepared,pz,py,px,pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl

end Crypto.BlsAggregateKeys.RISCV64
