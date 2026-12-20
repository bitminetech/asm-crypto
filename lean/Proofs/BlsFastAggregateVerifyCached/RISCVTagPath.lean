import Proofs.BlsFastAggregateVerifyCached.RISCVAtSlot
import Proofs.BlsFastAggregateVerifyCached.RISCVStatusReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

structure ProbeAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop extends LocateAccess l msg dst base a where
  readTag : ∀ i, l.table.reads i →
    (Access.read (l.table.slot i).base .double).permitted a.mem = true

structure AtTag (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (c : Cache) (s t : CPU) : Prop where
  pos : t.pc = if (c i).status = 0#64 then base+266#64 else base+214#64
  resident : Resident l msg a (n+1) left t
  input : t.reg 25#5 = (l.table.input i).base
  entry : t.reg 26#5 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : ProbeAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
    (z : AtSlot l msg base a n i (i::tail).length s t)

include g z ok in
theorem AtSlot.tag_value : tag t = (c i).status := by
  have e := g.data.table.slot i ok
  rw [← z.mem] at e
  rw [tag,show t.reg 26 = (l.table.slot i).base from z.entry]
  exact congrArg BlsKeyCacheFill.Entry.status e

include g z ok in
theorem AtSlot.tag_pc :
    (tagged t).pc = if (c i).status = 0#64 then base+266#64 else base+214#64 := by
  simp only [tagged,z.tag_value g ok,z.pos,BitVec.add_assoc]
  split <;> rfl

include g z ok in
theorem AtSlot.result :
    AtTag l msg base a n i (i::tail).length c s (tagged t) := by
  have r := z.resident

  refine ⟨z.tag_pc g ok,⟨?_,?_,r.saved,?_⟩,?_,?_,z.mem⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [tagged,CPU.reg,CPU.put]
  · exact (show (tagged t).reg 2#5 = t.reg 2#5 by simp [tagged,CPU.reg,CPU.put]).trans r.sp
  · have u := r.fixed
    cases u
    constructor <;> simp_all (config := {decide := true}) [tagged,CPU.reg,CPU.put]
  · exact (show (tagged t).reg 25#5 = t.reg 25#5 by simp [tagged,CPU.reg,CPU.put]).trans z.input
  · exact (show (tagged t).reg 26#5 = t.reg 26#5 by simp [tagged,CPU.reg,CPU.put]).trans z.entry

include g z ok h in
theorem AtSlot.path : Replay base t (statusLog t) (tagged t) := by
  have grant := h.readTag i ⟨Table.member_of_drop g.progress,ok⟩
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Wrapper.status_linked t z.pos (h.entry.image t effect) (h.entry.code t effect)
  apply Wrapper.StatusAccess.grants
  constructor
  rw [show t.reg 26 = (l.table.slot i).base from z.entry]
  exact retained_access effect.access _ grant

#print axioms AtSlot.tag_value
#print axioms AtSlot.tag_pc
#print axioms AtSlot.result
#print axioms AtSlot.path

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
