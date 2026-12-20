import Proofs.BlsFastAggregateVerifyCached.ARMCommitted
import Proofs.BlsFastAggregateVerifyCached.ARMPublishTrace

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

open Publish (commit commit_path commitTrace store_events store_bound)
open Crypto.BlsKeyCacheFill (CopyAccess)

structure WriteAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop extends CallAccess l msg dst base a where
  grants : ∀ i, l.table.reads i → Publish.Access (l.table.single i) i (stack a) a.mem

theorem transport_copy {m u : Arm64.Memory} {src out : Address} {len : Nat}
    (r : Retained m u) (g : CopyAccess m out src len) : CopyAccess u out src len :=
  ⟨fun q => r.reads _ _ (g.read q),fun q => (retained_write_all r _ _).trans (g.write q)⟩

variable (h : WriteAccess l msg dst base a) (hi : l.table.reads i)
    (z : Validated l msg base fast a n i j keys c point t) (miss : ¬(c i).hit (keys i))

include h hi z in
theorem Validated.access : Publish.Access (l.table.single i) i (stack a) t.mem := by
  have g := h.grants i hi
  have r := z.data.effect.access
  exact ⟨(retained_write_all r _ _).trans g.tag,transport_copy r g.key,transport_copy r g.point⟩

include h hi z in
theorem Validated.publish :
    LinkedExecution (imageAt base) t (commitTrace t) (commit t) :=
  commit_path (h.entry.inputs.writes hi) z.located z.resident.sp (z.access h hi)
    z.pc (h.entry.image t z.data.effect) z.resident.live

include h hi z miss in
theorem Validated.published : Written l msg base fast a n i j keys c point (commit t) :=
  z.committed h.entry.inputs hi miss (z.access h hi)

variable (w : Written l msg base fast a n i j keys c point s) (valid : ValidCache l.table.count c)

include w hi valid in
theorem Written.to_add :
    (onHit 132 s).pc = if keyRejected keys i then base+664#64 else base+536#64 := by
  have tagEq : tag s = (updated keys c i i).status := by
    rw [tag,w.entry]
    exact congrArg BlsKeyCacheFill.Entry.status (w.data.table.slot i hi.2)
  simp only [onHit,State.setPC,tagEq,w.pos,updated_rejected valid hi.2 keys,BitVec.add_assoc]
  split <;> rfl

include w hi valid in
theorem Written.resolve : Resolved l msg base fast a n i j keys c point (onHit 132 s) := by
  have r := w.resident
  refine ⟨w.to_add hi valid,?_,?_,w.data⟩
  · refine ⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩
    · have u := r.regs
      cases u
      constructor <;> simp_all (config := {decide := true}) [onHit,State.setPC,State.setPState,
        State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write]
    · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩
  · exact w.entry

include w h hi in
theorem Written.gate :
    LinkedExecution (imageAt base) s (hitEvents s 132) (onHit 132 s) := by
  apply Wrapper.hit_linked s hit_checked.2 w.pos w.resident.live (h.entry.image s w.data.effect)
  rw [w.entry]
  exact w.data.effect.access.reads _ _ (h.readTag i hi)

#print axioms transport_copy
#print axioms Validated.access
#print axioms Validated.publish
#print axioms Validated.published
#print axioms Written.to_add
#print axioms Written.resolve
#print axioms Written.gate

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
