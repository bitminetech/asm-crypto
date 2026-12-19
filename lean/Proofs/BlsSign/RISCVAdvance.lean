import Proofs.BlsSign.Product
import Proofs.BlsSign.RISCVMulRun
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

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


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

structure Advance (l : Layout) (base : Address) (a s : CPU) : Prop where
  exit : Exit a s
  effect : Hashed l (a.reg 2) 3232 a.mem s.mem
  factors : Factors l (inputKey l a) (savedAt (a.reg 2) 144) s.mem
  pc : s.pc = base + BitVec.ofNat 64 CallSite.mul.start
  slot : s.reg 21 = l.work.base
  output : s.reg 20 = l.output

theorem Advance.view (h : Advance l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Resumed.advance (h : Resumed l base a s)
    (ok : accepted (inputKey l a) = true) (code : s.reg 10#5 = 0#64)
    (e : StatusRouted true s (routed s))
    : Advance l base a (routed s) := by
  obtain ⟨k,valid,_⟩ := accepted_scalar ok
  have hash := h.answer
  rw [code] at hash
  have factors : Factors l (inputKey l a) (savedAt (a.reg 2) 144) s.mem :=
    ⟨hash,k,valid,h.scalar k valid⟩
  refine ⟨e.leave h.exit,?_,?_,?_,?_,?_⟩
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact factors
  · rw [e.pc,h.pc,code,BitVec.add_assoc];rfl
  · rw [e.regs];exact h.slot
  · rw [e.regs];exact h.output

theorem advance_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Resumed l base a s) (y : Resumed l base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (cs : s.reg 10#5 = 0#64) (ct : t.reg 10#5 = 0#64)
    :
    ∃ e, List.length e ≤ 2 ∧ Replay base s e (routed s) ∧ Replay base t e (routed t) ∧
      Advance l base a (routed s) ∧ Advance l base b (routed t) := by
  have i := status_replay (base := base) true s x.pc (p.image _ x.view) (p.code _ x.view)
  have j := status_replay (base := base) true t y.pc (q.image _ y.view) (q.code _ y.view)
  exact ⟨_,by change 1 ≤ 2;decide,i,j,x.advance ok cs (route_status true s),y.advance ok' ct (route_status true t)⟩

#print axioms Advance.view
#print axioms Resumed.advance
#print axioms advance_pair

end Crypto.BlsSign.RISCV64.Stages
