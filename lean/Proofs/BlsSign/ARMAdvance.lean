import Proofs.BlsSign.Product
import Proofs.BlsSign.ARMMulRun
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)
def routed (base : Address) (s : State) := s.setPC (base + 116#64)

structure Advance (l : Layout) (base : Address) (fast : Bool) (a s : State) : Prop where
  exit : Exit fast a s
  effect : Hashed l (a.sp) 3136 a.mem s.mem
  factors : Factors l (inputKey l a) (savedAt (a.sp) 128) s.mem
  pc : s.pc = base + BitVec.ofNat 64 CallSite.mul.start
  slot : s.readReg64 .x23 = l.work.base
  output : s.readReg64 .x22 = l.output

theorem Advance.view (h : Advance l base fast a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Resumed.advance (h : Resumed l base fast a s)
    (ok : accepted (inputKey l a) = true) (code : s.readReg64 .x0 = 0#64)
    : Advance l base fast a (routed base s) := by
  obtain ⟨k,valid,_⟩ := accepted_scalar ok
  have hash := h.answer
  rw [code] at hash
  have factors : Factors l (inputKey l a) (savedAt (a.sp) 128) s.mem :=
    ⟨hash,k,valid,h.scalar k valid⟩
  have x := h.exit
  exact ⟨⟨x.valid,x.stack,x.saved,x.aligned,x.live,x.read,x.platform,x.vectors,x.scalar,x.fpsr,x.threadPointer⟩,
    h.effect,factors,rfl,h.slot,h.output⟩

theorem advance_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Resumed l base fast a s) (y : Resumed l base fast b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (cs : s.readReg64 .x0 = 0#64) (ct : t.readReg64 .x0 = 0#64)
    (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 2 ∧ LinkedExecution (imageAt base) s e (routed base s) ∧ LinkedExecution (imageAt base) t e (routed base t) ∧
      Advance l base fast a (routed base s) ∧ Advance l base fast b (routed base t) := by
  have i := status_replay (base := base) true true s x.pc cs (p.image _ x.view) x.exit.live
  have j := status_replay (base := base) true true t y.pc ct (q.image _ y.view) y.exit.live
  have same : s.sp = t.sp := by rw [x.exit.stack,y.exit.stack,stack]
  rw [same] at i
  exact ⟨_,by change 1 ≤ 2;decide,i,j,x.advance ok cs,y.advance ok' ct⟩

#print axioms Advance.view
#print axioms Resumed.advance
#print axioms advance_pair

end Crypto.BlsSign.ARM64.Stages
