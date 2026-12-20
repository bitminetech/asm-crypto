import Proofs.BlsFastAggregateVerifyCached.RISCVSeedPublic

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents)

def initTrace (s : CPU) := initXTrace s ++ initYTrace (initX s) ++ initZTrace (initY (initX s))

theorem setup_length (s : CPU) : (initTrace s).length = 109 := by
  rw [initTrace,List.length_append,List.length_append,initX_length,initY_length,initZ_length]

structure Sites (base : Addr) (s : CPU) : Prop where
  mid : (initX s).pc = base + 112#64
  end' : (initY (initX s)).pc = base + 148#64
  stack : (initX s).reg 2#5 = s.reg 2#5
  final : (initY (initX s)).reg 2#5 = s.reg 2#5

theorem sites (s : CPU) (base : Addr) (pc : s.pc = base + 74#64)
    (g : InitSpace (s.reg 2#5) (base + 16896#64)) : Sites base s := by
  have lit : s.pc + 16822#64 = base + 16896#64 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨mx,px,x⟩ := initX_effect s (by rw [lit];exact g.valid)
    (by rw [BitVec.add_zero];exact g.first) (by rw [lit,BitVec.add_zero];exact g.x)
  have mid : (initX s).pc + 16784#64 = base + 16896#64 := by
    rw [px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  obtain ⟨my,py,y⟩ := initY_effect _ (by rw [mid];exact g.valid)
    (by rw [x.stack];exact g.second) (by rw [mid,x.stack];exact g.y)
  refine ⟨?_,?_,x.stack,y.stack.trans x.stack⟩
  · rw [px,pc,BitVec.add_assoc];rfl
  · rw [py,px,pc,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem setup_public (base : Addr) (s t : CPU) (pc : s.pc = base + 74#64)
    (pc' : t.pc = base + 74#64) (sp : s.reg 2#5 = t.reg 2#5)
    (g : InitSpace (s.reg 2#5) (base + 16896#64)) : initTrace s = initTrace t := by
  have a := sites s base pc g
  have b := sites t base pc' (by rw [← sp];exact g)
  rw [initTrace,initTrace,initX_public (pc.trans pc'.symm) sp,
    initY_public (a.mid.trans b.mid.symm) (a.stack.trans (sp.trans b.stack.symm)),
    initZ_public (a.end'.trans b.end'.symm) (a.final.trans (sp.trans b.final.symm))]

theorem init_path {base : Addr} (s : CPU) (pc : s.pc = base + 74#64)
    (g : InitSpace (s.reg 2#5) (base + 16896#64))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (read : CanRead s (base+16896#64))
    (x : CanWrite s (s.reg 2#5+0#64))
    (y : CanWrite s (s.reg 2#5+48#64))
    (z : CanWrite s (s.reg 2#5+96#64)) :
    Replay base s (initTrace s) (prepared s) := by
  have p := sites s base pc g
  have a := initX_path s pc image entry read x
  obtain ⟨im,code⟩ := a.keeps_code image entry
  have b := initY_path _ p.mid im code (fun i hi => a.granted _ (read i hi))
    (by rw [p.stack]; exact fun i hi => a.granted _ (y i hi))
  obtain ⟨im',code'⟩ := b.keeps_code im code
  exact (a.append b).append (initZ_path _ p.end' im' code'
    (by rw [p.final];exact fun i hi => (a.append b).granted _ (z i hi)))

#print axioms setup_length
#print axioms sites
#print axioms setup_public
#print axioms init_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64
