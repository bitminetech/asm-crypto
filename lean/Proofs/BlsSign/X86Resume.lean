import Proofs.BlsSign.X86Point
import Proofs.BlsSign.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.BlsSkToPk (accepted)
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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.X86_64 (Context)

structure Resumed (l : Layout) (base : Address) (a s : Cpu) : Prop where
  exit : Exit a s
  effect : Hashed l (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem)
  answer : BlsHashToG2Point.Answer l.child (byteView s.mem) (s.regs.get .rax)
  pc : s.rip = base + 89#64
  scalar : ∀ k, BlsSecretKey.reference (inputKey l a) = some k →
    (Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) (a.regs.get .rsp - 88#64)).value =
      EthLib.Base.ByteOrder.ofLE k
  slot : s.regs.get .r14 = l.work.base
  output : s.regs.get .r13 = l.output

theorem Resumed.view (h : Resumed l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

variable [FeatureProfile]


theorem Entry.resumed {u : Cpu} (p : Entry l msg dst base hasADX ra a) (fits : l.fits)
    (d : Decided l msg base a u) (ok : accepted (inputKey l a) = true)
    (target : canonical (workerBase base) = true)
    (h : BlsHashToG2Point.X86_64.Stages.Outcome l.child (request u) s) :
    Resumed l base a s := by
  have e := d.to_worker p ok fits target
  obtain ⟨w,first⟩ := d.worker p ok fits e
  have w : Worker l msg dst a (request u) := w
  have room := p.inputs.room
  have child := Hashed.from_worker room.valid fits h.frame
  rw [w.stack] at child
  have bound : 96 + 2808 ≤ 2904 := by decide
  have full := Hashed.compose room bound w.frame child
  have preserve := Hashed.keep room bound child
  have same := first.trans (preserve.sub (fun _ hit =>
    (room.narrow (by decide : 96 ≤ 2904)).sub (by decide : 88 ≤ 96) hit))
  have saves := d.frame.data.preserved.trans (same.sub (fun _ hit =>
    (room.narrow (by decide : 88 ≤ 2904)).sub (by decide : 48 ≤ 88) hit))
  have scalar := d.frame.data.retain room (by decide) (by decide) same
  have link : Same (byteView a.mem) (byteView s.mem) (linkSlot a) :=
    fun q hit => full.frame q (fun z => p.link.scratch q ⟨room.valid.inside q z,hit⟩)
      (fun z => p.link.stack q ⟨z,hit⟩)
  refine ⟨?_,full,h.answer,h.abi.pc.trans e.link,scalar,(h.abi.preserved 4).trans w.slot,
    (h.abi.preserved 3).trans w.output⟩
  refine ⟨room.smaller (by decide : 48 ≤ 2904),?_,saves,h.abi.live,?_,p.link.target⟩
  · rw [h.abi.stack,w.stack,savedAt];bv_omega
  · rw [byteView_read64,byteView_read64]
    simpa [linkSlot,BlsXmd.ARM64.addr] using link.word p.link.valid 0 (by change 0+8 ≤ 8;decide)

#print axioms Resumed.view
#print axioms Entry.resumed

end Crypto.BlsSign.X86_64.Stages
