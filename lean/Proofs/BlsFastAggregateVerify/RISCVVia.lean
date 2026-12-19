import Proofs.BlsFastAggregateVerify.RISCVBegin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked

structure Through (s t : CPU) : Prop where
  key : t.reg 10#5 = s.reg 10#5
  message : t.reg 11#5 = s.reg 11#5
  signature : t.reg 12#5 = s.reg 12#5
  work : t.reg 13#5 = s.reg 13#5
  output : t.reg 14#5 = s.reg 14#5
  stack : t.reg 2#5 = s.reg 2#5

theorem through_gate (a : CPU) : Through (start a) (checked a) := by
  unfold checked
  generalize start a = u
  constructor <;> simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

def launch (base : Addr) (a : CPU) := entered .core base (checked a)

theorem Entry.checked_regs (p : Entry l msg dst base a) :
    EntryRegs l msg (checked a).pc (checked a) := by
  have h := through_gate a
  exact ⟨rfl,h.key.trans (p.capture.key.trans p.regs.key),
    h.message.trans (p.capture.msg.trans p.regs.message),
    h.signature.trans (p.capture.signature.trans p.regs.signature),
    h.work.trans (p.capture.work.trans p.regs.work),
    h.output.trans (p.capture.output.trans p.regs.output)⟩

theorem Entry.checked_stack (p : Entry l msg dst base a) :
    (checked a).reg 2#5 = (stack a).body :=
  (through_gate a).stack.trans p.capture.stack


theorem Entry.prefix (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e : List (List Access), e.length = 21 ∧
      Replay base a e (launch base a) ∧ Replay base b e (launch base b) := by
  obtain ⟨_,len,r,t⟩ := p.begin_pair q sp
  have x := p.frame_checked.effect l
  have y := q.frame_checked.effect l
  obtain ⟨_,n,h,g⟩ := invoke_paired .core _ _ (p.next_pc fit) (q.next_pc fit)
    (p.image _ x) (q.image _ y) (p.code _ x) (q.code _ y)
  exact ⟨_,by rw [List.length_append,len,n],r.append h,t.append g⟩

#print axioms through_gate
#print axioms Entry.checked_regs
#print axioms Entry.checked_stack
#print axioms Entry.prefix

end Crypto.BlsFastAggregateVerify.RISCV64.Stages
