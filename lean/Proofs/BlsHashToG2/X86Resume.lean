import Proofs.BlsHashToG2.X86Point
import Proofs.BlsHashToG2.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.X86_64 (Context)

structure Resumed (l : Layout) (base : Address) (a s : Cpu) : Prop where
  exit : Exit a s
  effect : Hashed l (a.regs.get .rsp) 3064 (byteView a.mem) (byteView s.mem)
  answer : BlsHashToG2Point.Answer l.child (byteView s.mem) (s.regs.get .rax)
  pc : s.rip = base + 79#64
  slot : s.regs.get .r14 = l.work.base
  output : s.regs.get .r13 = l.output

theorem Resumed.view (h : Resumed l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

theorem push_keep {site : CallSite} (e : Entered fast base site s t)
    (room : Space l (a.regs.get .rsp) 3064) (stack : s.regs.get .rsp = a.regs.get .rsp - 248#64) :
    Same (byteView s.mem) (byteView t.mem) (stackRegion (a.regs.get .rsp) 248) := by
  intro p hp
  rw [e.memory,Crypto.X86_64.byteView_write64,stack]
  apply write64_cells_outside
  have valid : (stackRegion (a.regs.get .rsp - 248#64) 8).Valid := by
    apply Crypto.HMACSHA256.stackRegion_valid
    have h := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 248
      (Nat.le_trans (by decide) room.available)
    change (a.regs.get .rsp - 248#64).toNat + 248 = _ at h
    have := room.available
    omega
  apply caller_outside_delta _ valid p
  exact fun hit => room.slots (by decide : 248+8 ≤ 3064) p ⟨hp,hit⟩

variable [FeatureProfile]

theorem Entry.resumed (p : Entry l msg dst base hasADX ra a) (fits : l.fits)
    (target : canonical (workerBase base) = true)
    (h : BlsHashToG2Point.X86_64.Stages.Outcome l.child (request a) s) :
    Resumed l base a s := by
  have e := p.to_worker fits target
  have w : Worker l msg dst a (request a) := p.inputs.worker p.capture fits e
  have room := p.inputs.room
  have child := Hashed.from_worker room.valid fits h.frame
  rw [w.stack] at child
  have bound : 256 + 2808 ≤ 3064 := by decide
  have full := Hashed.compose room bound w.frame child
  have preserve := Hashed.keep room bound child

  have same := (push_keep e room p.gate_sp).trans
    (preserve.sub (fun _ hit => (room.narrow (by decide : 256 ≤ 3064)).sub (by decide : 248 ≤ 256) hit))
  have save : (gateEnd a).mem = pushedMemory a 6 := p.capture.memory
  have link : Same (byteView a.mem) (byteView s.mem) (linkSlot a) :=
    fun q hit => full.frame q (fun z => p.link.scratch q ⟨room.valid.inside q z,hit⟩)
      (fun z => p.link.stack q ⟨z,hit⟩)
  refine ⟨?_,full,h.answer,h.abi.pc.trans e.link,(h.abi.preserved 4).trans w.slot,
    (h.abi.preserved 3).trans w.output⟩
  refine ⟨room.smaller (by decide : 48 ≤ 3064),?_,?_,h.abi.live,?_,p.link.target⟩
  · rw [h.abi.stack,w.stack,savedAt];bv_omega
  · rw [← save]
    exact same.sub (fun _ hit => (room.narrow (by decide : 248 ≤ 3064)).sub (by decide) hit)
  · rw [byteView_read64,byteView_read64]
    simpa [linkSlot,BlsXmd.ARM64.addr] using link.word p.link.valid 0 (by change 0+8 ≤ 8;decide)

#print axioms Resumed.view
#print axioms push_keep
#print axioms Entry.resumed

end Crypto.BlsHashToG2.X86_64.Stages
