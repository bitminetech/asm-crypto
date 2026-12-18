import Proofs.BlsAggregate.RISCVStoreFrame
import Proofs.BlsAggregate.Memory

set_option maxRecDepth 22000
set_option maxHeartbeats 3900000

namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.BlsFp12Conjugate (copiedRegion)

def putX (s : CPU) := runCopy (execute OneSite.infinityX.setup s) 6
def initX (s : CPU) := zeroLoop (execute (zeroSetup .infinityX) (putX s)) 6
def putY (s : CPU) := runCopy (execute OneSite.infinityY.setup (initX s)) 6
def initDone (s : CPU) := zeroLoop (execute (zeroSetup .infinityYZ) (putY s)) 18

theorem init_saved (s : CPU) (r : Reg) (h : keep r) : (initDone s).reg r = s.reg r :=
  (zero_saved .infinityYZ (putY s) r h).trans ((one_saved .infinityY (initX s) r h).trans
    ((zero_saved .infinityX (putX s) r h).trans (one_saved .infinityX s r h)))

structure InitGrants (base sp : Addr) : Prop where
  literal : (copiedRegion (base + 24608#64) 6).Valid
  x : (copiedRegion sp 6).Valid
  y : (copiedRegion (sp + 96#64) 6).Valid
  sepX : (copiedRegion sp 6).Disjoint (copiedRegion (base + 24608#64) 6)
  sepY : (copiedRegion (sp + 96#64) 6).Disjoint (copiedRegion (base + 24608#64) 6)

structure InitEffect (base : Addr) (s t : CPU) : Prop where
  memory : t.mem = infinityStores s.mem (s.reg 2) (base + 24608#64)
  saved : ∀ r : Reg, keep r → t.reg r = s.reg r
  pc : t.pc = base + 180#64

theorem init_effect (base : Addr) (s : CPU) (pc : s.pc = base + 74#64)
    (g : InitGrants base (s.reg 2)) : InitEffect base s (initDone s) := by
  have x := store_one .infinityX base s pc g.literal g.x g.sepX
  have px : (putX s).pc = base + 108#64 := one_store_exit .infinityX base s pc g.literal g.x g.sepX
  have zx := zero_store_exit .infinityX base (putX s) px
  have next : (initX s).pc = base + 126#64 := zx.1
  have spX : (putX s).reg 2#5 = s.reg 2#5 := x.2
  have spXz : (initX s).reg 2#5 = s.reg 2#5 := zx.2.trans spX
  have dy : OneSite.infinityY.destination (initX s) = s.reg 2#5 + 96#64 := by
    change (initX s).reg 2#5 + 96#64 = _
    rw [spXz]
  have y := store_one .infinityY base (initX s) next g.literal
    (by rw [dy]; exact g.y) (by rw [dy]; exact g.sepY)
  have py : (putY s).pc = base + 162#64 := one_store_exit .infinityY base (initX s) next g.literal
    (by rw [dy]; exact g.y) (by rw [dy]; exact g.sepY)
  have spY : (putY s).reg 2#5 = s.reg 2#5 := y.2.trans spXz
  refine ⟨?_,init_saved s,(zero_store_exit .infinityYZ base (putY s) py).1⟩
  have mx := x.1
  have my := y.1
  have hiX := zero_output .infinityX (putX s)
  have hiY := zero_output .infinityYZ (putY s)
  change (initDone s).mem = _ at hiY
  change (initX s).mem = _ at hiX
  change (putY s).mem = _ at my
  change (putX s).mem = _ at mx
  rewrite [hiY,spY,my,dy,hiX,spX,mx]
  rfl

#print axioms init_saved
#print axioms init_effect

end Crypto.BlsAggregate.RISCV64
