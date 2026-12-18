import Proofs.BlsAggregate.ARMSetup
import Proofs.BlsAggregate.Memory
import Proofs.AES128CTR.ARM64Registers

set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

namespace Crypto.BlsAggregate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.Poly1305.ARM64 (run_append)

def putX (s : State) := runDecoded OneSite.infinityX.code s
def initX (s : State) := runDecoded (zeroCode .infinityX) (putX s)
def putY (s : State) := runDecoded OneSite.infinityY.code (initX s)
def initDone (s : State) := runDecoded (zeroCode .infinityYZ) (putY s)

theorem init_run (s : State) : runDecoded initCode s = initDone s := by
  simp only [initCode, run_append, initDone, putY, initX, putX]

theorem init_saved (s : State) : RegisterFrame nativeSaved s (initDone s) := by
  rw [← init_run]
  exact decoded_register_frame _ _ _ (by decide +kernel)

def canClear (s : State) (site : ZeroSite) :=
  ∀ i : Fin site.words, s.mem.canWrite
    (site.dest s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure InitGrants (base : BitVec 64) (s : State) : Prop where
  x : CopyReady s (base + 30864#64) (OneSite.infinityX.dest s) 3
  xHigh : canClear (putX s) .infinityX
  y : CopyReady (initX s) (base + 30864#64) (OneSite.infinityY.dest (initX s)) 3
  yz : canClear (putY s) .infinityYZ

structure InitEffect (base : BitVec 64) (s t : State) : Prop where
  memory : t.mem = infinityStores s.mem s.sp (base + 30864#64)
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = base + 180#64
  regs : RegisterFrame nativeSaved s t

theorem init_effect (base : BitVec 64) (s : State) (pc : s.pc = base + 52#64)
    (grants : InitGrants base s) : InitEffect base s (initDone s) := by
  have x := write_one .infinityX base s pc grants.x
  have xz := zero_output .infinityX (putX s) grants.xHigh
  have next : (initX s).pc = base + 104#64 := by
    rw [initX,xz.2.1,putX,x.pc,pc]
    simp only [BitVec.add_assoc]
    rfl
  have y := write_one .infinityY base (initX s) next grants.y
  have yz := zero_output .infinityYZ (putY s) grants.yz
  have spX : (putX s).sp = s.sp := x.stack
  have spXz : (initX s).sp = s.sp := xz.2.2.1.trans spX
  have spY : (putY s).sp = s.sp := y.stack.trans spXz
  refine ⟨?_, yz.2.2.1.trans spY, yz.2.2.2.1.trans (y.live.trans (xz.2.2.2.1.trans x.live)),
    ?_, init_saved s⟩
  · have dx : OneSite.infinityX.dest s = s.sp := by
      change s.sp + 0#64 = _
      rw [BitVec.add_zero]
    have dy : OneSite.infinityY.dest (initX s) = s.sp + 96#64 := by
      change (initX s).sp + 96#64 = _
      rw [spXz]
    rewrite [initDone,yz.1,spY]
    have my := y.memory
    change (putY s).mem = _ at my
    have mx := x.memory
    change (putX s).mem = _ at mx
    rewrite [my,dy,initX,xz.1,spX,mx,dx]
    rfl
  · rw [initDone,yz.2.1,putY,y.pc,next]
    simp only [BitVec.add_assoc]
    rfl

#print axioms init_run
#print axioms init_saved
#print axioms init_effect

end Crypto.BlsAggregate.ARM64
