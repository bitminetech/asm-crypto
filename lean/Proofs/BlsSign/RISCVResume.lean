import Proofs.BlsSign.RISCVPoint
import Proofs.BlsSign.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.BlsSkToPk (accepted)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.RISCV64 (Context)

structure Resumed (l : Layout) (base : Address) (a s : CPU) : Prop where
  exit : Exit a s
  effect : Hashed l (a.reg 2) 3232 a.mem s.mem
  answer : BlsHashToG2Point.Answer l.child s.mem (s.reg 10#5)
  pc : s.pc = base + 86#64
  scalar : ∀ k, BlsSecretKey.reference (inputKey l a) = some k →
    (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (a.reg 2 - 144#64)).value =
      EthLib.Base.ByteOrder.ofLE k
  slot : s.reg 21#5 = l.work.base
  output : s.reg 20#5 = l.output

theorem Resumed.view (h : Resumed l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩


theorem Entry.resumed {u : CPU} (p : Entry l msg dst base a) (fits : l.fits)
    (d : Decided l msg base a u) (ok : accepted (inputKey l a) = true)
    (h : BlsHashToG2Point.RISCV64.Stages.Outcome l.child (request base u) s) :
    Resumed l base a s := by
  have e := entered_effect .point base (afterGate u)
  obtain ⟨w,first⟩ := d.worker p ok fits e
  have w : Worker l msg dst a (request base u) := w
  have room := p.inputs.room
  have child := Hashed.from_worker room.valid fits h.frame
  rw [w.stack] at child
  have bound : 144 + 3088 ≤ 3232 := by decide
  have full := Hashed.compose room bound w.frame child
  have preserve := Hashed.keep room bound child
  have same := first.trans (preserve.sub (fun _ hit =>
    (room.narrow (by decide : 144 ≤ 3232)).sub (by decide : 144 ≤ 144) hit))
  have saves := d.frame.data.preserved.trans (same.sub (fun _ hit =>
    (room.narrow (by decide : 144 ≤ 3232)).sub (by decide : 112 ≤ 144) hit))
  have scalar := d.frame.data.retain room (by decide) (by decide) same
  have cap := d.frame.gate
  refine ⟨?_,full,h.answer,h.returned.trans e.link,scalar,(h.abi.saved 6).trans w.slot,
    (h.abi.saved 5).trans w.output⟩
  exact ⟨room.smaller (by decide : 112 ≤ 3232),h.abi.stack.trans w.stack,saves,
    h.abi.gp.trans (e.gp.trans cap.gp),h.abi.tp.trans (e.tp.trans cap.tp)⟩

#print axioms Resumed.view
#print axioms Entry.resumed

end Crypto.BlsSign.RISCV64.Stages
