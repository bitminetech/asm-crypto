import Proofs.BlsFastAggregateVerifyCached.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


theorem Entry.preflight (p : Entry l msg dst base a) :
    Replay base (start a) (gateLog (start a)) (checked a) := by
  unfold checked
  exact Wrapper.header_linked _ p.at_gate (p.image _ (p.effect.effect l))
    (p.code _ (p.effect.effect l)) p.header.grants

theorem Entry.begin_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e : List (List Access), e.length = 19 ∧ Replay base a e (checked a) ∧ Replay base b e (checked b) := by
  have eq : gateLog (start a) = gateLog (start b) := by
    rw [gateLog,gateLog,p.at_gate,q.at_gate,p.message,q.message,p.work,q.work]
  obtain ⟨e,len,left,right⟩ := Wrapper.capture_paired a b p.regs.pc q.regs.pc sp
    (p.image _ ⟨.refl _,fun _ _ _ _ _ => rfl⟩) (q.image _ ⟨.refl _,fun _ _ _ _ _ => rfl⟩) (p.code _ ⟨.refl _,fun _ _ _ _ _ => rfl⟩) (q.code _ ⟨.refl _,fun _ _ _ _ _ => rfl⟩)
    p.save q.save
  have left : Replay base a e (start a) := by unfold start; exact left
  have right : Replay base b e (start b) := by unfold start; exact right
  exact ⟨_,by rw [List.length_append,len];rfl,left.append p.preflight,
    right.append (by rw [eq];exact q.preflight)⟩

#print axioms Entry.preflight
#print axioms Entry.begin_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
