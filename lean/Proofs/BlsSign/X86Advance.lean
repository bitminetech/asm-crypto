import Proofs.BlsSign.Product
import Proofs.BlsSign.X86MulRun
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)

structure Advance (l : Layout) (base : Address) (a s : Cpu) : Prop where
  exit : Exit a s
  effect : Hashed l (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem)
  factors : Factors l (inputKey l a) (savedAt (a.regs.get .rsp) 88) (byteView s.mem)
  pc : s.rip = base + BitVec.ofNat 64 CallSite.mul.start
  slot : s.regs.get .r14 = l.work.base
  output : s.regs.get .r13 = l.output

theorem Advance.view (h : Advance l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Resumed.advance (h : Resumed l base a s)
    (ok : accepted (inputKey l a) = true) (code : s.regs.get .rax = 0#64)
    (e : Routed true s (routed s))
    : Advance l base a (routed s) := by
  obtain ⟨k,valid,_⟩ := accepted_scalar ok
  have hash := h.answer
  rw [code] at hash
  have factors : Factors l (inputKey l a) (savedAt (a.regs.get .rsp) 88) (byteView s.mem) :=
    ⟨hash,k,valid,h.scalar k valid⟩
  refine ⟨e.leave h.exit,?_,?_,?_,?_,?_⟩
  · rw [e.memory];exact h.effect
  · rw [e.memory];exact factors
  · rw [e.pc,h.pc,code,BitVec.add_assoc];rfl
  · rw [e.registers];exact h.slot
  · rw [e.registers];exact h.output

theorem advance_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (x : Resumed l base a s) (y : Resumed l base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (cs : s.regs.get .rax = 0#64) (ct : t.regs.get .rax = 0#64)
    :
    ∃ e, List.length e ≤ 2 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (routed s) ∧ LinkedReplay (profileWrapperFamily fast base) rb t e (routed t) ∧
      Advance l base a (routed s) ∧ Advance l base b (routed t) := by
  obtain ⟨e,i,j,u,v,n⟩ := status_paired fast true s t x.pc y.pc
    x.exit.live y.exit.live (p.image _ x.view) (q.image _ y.view) p.code q.code p.failed
  exact ⟨e,n.le,i,j,x.advance ok cs u,y.advance ok' ct v⟩

#print axioms Advance.view
#print axioms Resumed.advance
#print axioms advance_pair

end Crypto.BlsSign.X86_64.Stages
