import Proofs.BlsFastAggregateVerifyCached.RISCVProbe
import Proofs.BlsFastAggregateVerifyCached.RISCVHitReplay
import Proofs.BlsFastAggregateVerifyCached.RISCVHitJump
import Proofs.BlsFastAggregateVerifyCached.Rejected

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


structure Resolved (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : CPU) : Prop where
  pos : t.pc = if keyRejected keys i then base+428#64 else base+350#64
  resident : Resident l msg a (n+1) left t
  entry : t.reg 26#5 = (l.table.slot i).base
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base a n i (i::tail).length keys c s t) (used : (c i).hit (keys i)) (valid : ValidCache l.table.count c)

include z used in
theorem AtProbe.hit_site : t.pc = base+254#64 := by rw [z.pos,if_pos used]

include z g ok in
theorem AtProbe.tag_value : tag t = (c i).status := by
  have e := g.data.table.slot i ok
  rw [← z.mem] at e
  rw [tag,show t.reg 26 = (l.table.slot i).base from z.entry]
  exact congrArg BlsKeyCacheFill.Entry.status e

include z g ok used valid in
theorem AtProbe.hit_pc :
    (onHit t).pc = if keyRejected keys i then base+428#64 else base+264#64 := by
  simp only [onHit,z.tag_value g ok,z.hit_site used,hit_rejected valid ok used,BitVec.add_assoc]
  split <;> rfl

include z g ok h used in
theorem AtProbe.hit_path : Replay base t (hitLog t) (onHit t) := by
  have grant := h.readTag i ⟨Table.member_of_drop g.progress,ok⟩
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Wrapper.hit_linked t (z.hit_site used) (h.entry.image t effect) (h.entry.code t effect)
  apply Wrapper.HitAccess.grants
  constructor
  rw [show t.reg 26 = (l.table.slot i).base from z.entry]
  exact retained_access effect.access _ grant

include z in
theorem AtProbe.hit_resident :
    Resident l msg a (n+1) (i::tail).length (onHit t) := by
  have r := z.resident
  refine ⟨?_,?_,r.saved,?_⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [onHit,CPU.reg,CPU.put]
  · exact (show (onHit t).reg 2#5 = t.reg 2#5 by simp [onHit,CPU.reg,CPU.put]).trans r.sp
  · have u := r.fixed
    cases u
    constructor <;> simp_all (config := {decide := true}) [onHit,CPU.reg,CPU.put]

def hitResult (base : Address) (bad : Bool) (t : CPU) :=
  if bad then onHit t else {(onHit t) with pc := base+350#64}

include z g ok used valid in
theorem AtProbe.resolved :
    Resolved l msg base a n i (i::tail).length keys c point (hitResult base (keyRejected keys i) t) := by
  have pos := z.hit_pc g ok used valid
  have r := z.hit_resident
  have d := g.data
  rw [← z.mem] at d
  have entry : (onHit t).reg 26#5 = (l.table.slot i).base := by
    exact (show (onHit t).reg 26#5 = t.reg 26#5 by simp [onHit,CPU.reg,CPU.put]).trans z.entry
  unfold hitResult
  have updated : SumState l (stack a) (memory a) keys (updated keys c i) point (memory t) := by
    rw [updated_hit used];exact d
  split
  · rename_i bad
    refine ⟨?_,r,entry,updated⟩
    rw [if_pos bad] at pos ⊢
    exact pos
  · refine ⟨?_,?_,entry,updated⟩
    · split <;> first | rfl | contradiction
    · exact ⟨⟨r.regs.key,r.regs.cursor,r.regs.cache,r.regs.message,r.regs.signature,
        r.regs.work,r.regs.output,r.regs.remaining⟩,r.sp,r.saved,⟨r.fixed.gp,r.fixed.tp⟩⟩

#print axioms AtProbe.hit_site
#print axioms AtProbe.tag_value
#print axioms AtProbe.hit_pc
#print axioms AtProbe.hit_path
#print axioms AtProbe.hit_resident
#print axioms AtProbe.resolved

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
