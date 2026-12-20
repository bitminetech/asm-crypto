import Proofs.BlsFastAggregateVerifyCached.ARMAtSlot
import Proofs.BlsFastAggregateVerifyCached.ARMStatusReplay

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

structure ProbeAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop extends LocateAccess l msg dst base a where
  readTag : ∀ i, l.table.reads i →
    a.mem.canRead (l.table.slot i).base 8 = true

structure AtTag (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (c : Cache) (s t : State) : Prop where
  pos : t.pc = if (c i).status = 0#64 then base+408#64 else base+300#64
  resident : Resident l msg fast a (n+1) left t
  input : t.readReg64 .x27 = (l.table.input i).base
  entry : t.readReg64 .x28 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : ProbeAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)
    (z : AtSlot l msg base fast a n i (i::tail).length s t)

include g z ok in
theorem AtSlot.tag_value : tag t = (c i).status := by
  have e := g.data.table.slot i ok
  rw [← z.mem] at e
  rw [tag,z.entry]
  exact congrArg BlsKeyCacheFill.Entry.status e

include g z ok in
theorem AtSlot.tag_pc :
    (tagged t).pc = if (c i).status = 0#64 then base+408#64 else base+300#64 := by
  simp only [tagged,State.setPC,z.tag_value g ok,z.pos,BitVec.add_assoc]
  split <;> rfl

include g z ok in
theorem AtSlot.result :
    AtTag l msg base fast a n i (i::tail).length c s (tagged t) := by
  have r := z.resident

  refine ⟨z.tag_pc g ok,⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩,z.input,z.entry,z.mem⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [tagged,State.setPC,
      State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write]
  · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

include g z ok h in
theorem AtSlot.path : LinkedExecution (imageAt base) t (statusEvents t) (tagged t) := by
  have grant := h.readTag i ⟨Table.member_of_drop g.progress,ok⟩
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Wrapper.status_linked t z.pos z.resident.live (h.entry.image t effect)
  rw [z.entry]
  exact effect.access.reads _ _ grant

#print axioms AtSlot.tag_value
#print axioms AtSlot.tag_pc
#print axioms AtSlot.result
#print axioms AtSlot.path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
