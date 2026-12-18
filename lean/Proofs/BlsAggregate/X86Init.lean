import Proofs.BlsAggregate.X86StoreFrame
import Proofs.BlsAggregate.Memory

set_option maxRecDepth 27000
set_option maxHeartbeats 5200000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.BlsFp12Conjugate (copiedRegion)

def putX (s : Cpu) := execute OneSite.infinityX.code s
def initX (s : Cpu) := execute (zeroCode .infinityX) (putX s)
def putY (s : Cpu) := execute OneSite.infinityY.code (initX s)
def initDone (s : Cpu) := execute (zeroCode .infinityYZ) (putY s)

theorem init_run (s : Cpu) : execute initCode s = initDone s := by
  simp only [initCode, execute_append, initDone, putY, initX, putX]

structure StoreFrame (s t : Cpu) (bytes : Nat) : Prop where
  sp : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ r : GPR, r = .rbp ∨ r = .r12 ∨ r = .r13 → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 bytes

theorem one_frame (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    StoreFrame s (execute site.code s) (7 + site.target.len + 46) := by
  have top := one_replay_frame .rbp (.inl rfl) site base s live pc
  exact ⟨top.1,fun r h => (one_replay_frame r h site base s live pc).2.1,
    top.2.2.1,top.2.2.2⟩

theorem zero_frame (site : ZeroSite) (s : Cpu) (live : s.ms = none) :
    StoreFrame s (execute (zeroCode site) s) (zeroLength site + 2 + 7 * site.words) :=
  ⟨(zero_replay_frame .rbp (.inl rfl) site s live).1,
    fun r h => (zero_replay_frame r h site s live).2,
    zero_replay_live site s live,zero_replay_pc site s live⟩

structure InitGrants (base sp : Val) : Prop where
  literal : (copiedRegion (base + 37832#64) 6).Valid
  x : (copiedRegion sp 6).Valid
  y : (copiedRegion (sp + 96#64) 6).Valid
  sepX : (copiedRegion sp 6).Disjoint (copiedRegion (base + 37832#64) 6)
  sepY : (copiedRegion (sp + 96#64) 6).Disjoint (copiedRegion (base + 37832#64) 6)

structure InitEffect (base : Val) (s t : Cpu) : Prop where
  memory : byteView t.mem = infinityStores (byteView s.mem) (s.regs.get .rsp) (base + 37832#64)
  frame : StoreFrame s t 300
  pc : t.rip = base + 343#64

theorem init_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = base + 43#64)
    (g : InitGrants base (s.regs.get .rsp)) : InitEffect base s (initDone s) := by
  have x : StoreFrame s (putX s) 57 := one_frame .infinityX base s live pc
  have xz : StoreFrame (putX s) (initX s) 49 := zero_frame .infinityX _ x.live
  have next : (initX s).rip = base + 149#64 := by
    rw [xz.pc,x.pc,pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have y : StoreFrame (initX s) (putY s) 58 := one_frame .infinityY base _ xz.live next
  have yz : StoreFrame (putY s) (initDone s) 136 := zero_frame .infinityYZ _ y.live
  have spX := xz.sp.trans x.sp
  have spY := y.sp.trans spX
  have endPC : (initDone s).rip = s.rip + 300#64 := by
    rw [yz.pc,y.pc,xz.pc,x.pc]
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨?_,⟨yz.sp.trans spY,fun r h => (yz.saved r h).trans ((y.saved r h).trans
    ((xz.saved r h).trans (x.saved r h))),yz.live,endPC⟩,by rw [endPC,pc,BitVec.add_assoc];rfl⟩
  have dy : OneSite.infinityY.destination (initX s) = s.regs.get .rsp + 96#64 := by
    change (initX s).regs.get .rsp + 96#64 = _
    rw [spX]
  have my := store_one .infinityY base (initX s) xz.live next g.literal
    (by rw [dy]; exact g.y) (by rw [dy]; exact g.sepY)
  have mx := store_one .infinityX base s live pc g.literal g.x g.sepX
  change byteView (putY s).mem = _ at my
  change byteView (putX s).mem = _ at mx
  rewrite [initDone,zero_output _ _ y.live,spY,my,dy,initX,zero_output _ _ x.live,x.sp,mx]
  rfl

#print axioms init_run
#print axioms one_frame
#print axioms zero_frame
#print axioms init_effect

end Crypto.BlsAggregate.X86_64
