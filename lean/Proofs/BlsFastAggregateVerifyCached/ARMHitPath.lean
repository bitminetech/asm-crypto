import Proofs.BlsFastAggregateVerifyCached.ARMProbe
import Proofs.BlsFastAggregateVerifyCached.ARMHitReplay
import Proofs.BlsFastAggregateVerifyCached.ARMHitJump
import Proofs.BlsFastAggregateVerifyCached.Rejected

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}


structure Resolved (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : State) : Prop where
  pos : t.pc = if keyRejected keys i then base+664#64 else base+536#64
  resident : Resident l msg fast a (n+1) left t
  entry : t.readReg64 .x28 = (l.table.slot i).base
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base fast a n i (i::tail).length keys c s t) (used : (c i).hit (keys i)) (valid : ValidCache l.table.count c)

include z used in
theorem AtProbe.hit_site : t.pc = base+392#64 := by rw [z.pos,if_pos used]

include z g ok in
theorem AtProbe.tag_value : tag t = (c i).status := by
  have e := g.data.table.slot i ok
  rw [← z.mem] at e
  rw [tag,z.entry]
  exact congrArg BlsKeyCacheFill.Entry.status e

include z g ok used valid in
theorem AtProbe.hit_pc :
    (onHit 264 t).pc = if keyRejected keys i then base+664#64 else base+404#64 := by
  simp only [onHit,State.setPC,z.tag_value g ok,z.hit_site used,hit_rejected valid ok used,BitVec.add_assoc]
  split <;> rfl

include z g ok h used in
theorem AtProbe.hit_path : LinkedExecution (imageAt base) t (hitEvents t 264) (onHit 264 t) := by
  have grant := h.readTag i ⟨Table.member_of_drop g.progress,ok⟩
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Wrapper.hit_linked t hit_checked.1 (z.hit_site used) z.resident.live (h.entry.image t effect)
  rw [z.entry]
  exact effect.access.reads _ _ grant

include z in
theorem AtProbe.hit_resident :
    Resident l msg fast a (n+1) (i::tail).length (onHit 264 t) := by
  have r := z.resident
  refine ⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [onHit,State.setPC,State.setPState,
      State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write]
  · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

def hitResult (base : Address) (bad : Bool) (t : State) :=
  if bad then onHit 264 t else ((onHit 264 t).setPC (base+536#64))

include z g ok used valid in
theorem AtProbe.resolved :
    Resolved l msg base fast a n i (i::tail).length keys c point (hitResult base (keyRejected keys i) t) := by
  have pos := z.hit_pc g ok used valid
  have r := z.hit_resident
  have d := g.data
  rw [← z.mem] at d
  have entry : (onHit 264 t).readReg64 .x28 = (l.table.slot i).base := z.entry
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
        r.regs.work,r.regs.output,r.regs.remaining⟩,r.sp,r.saved,r.live,
        r.fixed.trans ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩⟩

#print axioms AtProbe.hit_site
#print axioms AtProbe.tag_value
#print axioms AtProbe.hit_pc
#print axioms AtProbe.hit_path
#print axioms AtProbe.hit_resident
#print axioms AtProbe.resolved

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
