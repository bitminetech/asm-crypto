import Proofs.KzgBatchInverse.ARMCopyTrace
import Proofs.KzgBatchInverse.ARMJoint

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)

def blockSize (k : Transfer) : Nat := 4 * 4

structure SavedBlock (c : Context) (i off : Nat) (k : Transfer) (s t : State) (es : List InstructionObservation) : Prop where
  path : c.Path s es t
  cursor : Cursor c i (off + blockSize k) t
  store : Stored (k.dst c.frame (slot c.req.dest i)) (view s) (view t) (residue (view s) (k.src c.frame).base)
  input : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x24 = s.readReg64 .x24

variable {c d : Context} {s t : State} {i off : Nat} {k : Transfer}

theorem Cursor.destination (h : Cursor c i off s)
    (dst : k = .output → s.readReg64 .x24 = (slot c.req.dest i).base) :
    k.dest s.sp (s.readReg64 .x24) = (k.dst c.frame (slot c.req.dest i)).base := by
  rw [h.stack]
  cases k with
  | output => exact dst rfl
  | _ => rfl

theorem Cursor.copyOK (h : Cursor c i off s) (hi : i < c.req.count)
    (dst : k = .output → s.readReg64 .x24 = (slot c.req.dest i).base) :
    ReadBlock s.mem (k.source s.sp) ∧ WriteBlock s.mem (k.dest s.sp (s.readReg64 .x24)) := by
  have rights := h.layout.transport hi k
  rw [h.destination dst,h.stack]
  exact ⟨h.ready.readable rights.read,h.ready.writable rights.write rights.inside⟩

theorem Cursor.save (h : Cursor c i off s) (hi : i < c.req.count)
    (dst : k = .output → s.readReg64 .x24 = (slot c.req.dest i).base)
    (checked : checkStraightLine wrapper off (copyBlock k) = true) :
    SavedBlock c i off k s (runDecoded (copyBlock k) s) (decodedEvents (copyBlock k) s) := by
  have rights := h.layout.transport hi k
  have acc := h.copyOK hi dst
  have eff := block_effect k s h.aligned acc.1 acc.2
  have path : c.Path s (decodedEvents (copyBlock k) s) (movedBlock k s) := by
    rw [← eff]
    exact segment checked h.pc h.ready.code (by rw [eff];exact h.live)
  rw [eff]
  have store : Stored (k.dst c.frame (slot c.req.dest i)) (view s) (view (movedBlock k s))
      (residue (view s) (k.src c.frame).base) := by
    change Stored _ s.mem (writeLimbs s.mem (k.dest s.sp (s.readReg64 .x24))
      (readLimbs s.mem (k.source s.sp))) _
    rw [h.destination dst,h.stack]
    exact stored_limbs s.mem _ rights.write.valid rfl _
  have active : Active c (movedBlock k s) := by
    have b := h.layout.good.blocks
    cases k with
    | output => exact h.active.output path (store.frame.widen (h.layout.valid.writes hi))
    | product => exact h.active.stack path store.frame b.2.2.2.1 b.2.2.2.2.2.1
    | inverse => exact h.active.stack path store.frame b.2.2.2.2.1 b.2.2.2.2.2.2
  refine ⟨path,⟨⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩,active,?_⟩,store,rfl,rfl⟩
  change s.pc + 16#64 = _
  rw [h.pc,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem Cursor.save_public (h : Cursor c i off s) (g : Cursor d i off t)
    (same : Public c d) (hi : i < c.req.count)
    (dst : k = .output → s.readReg64 .x24 = (slot c.req.dest i).base)
    (other : k = .output → t.readReg64 .x24 = (slot d.req.dest i).base) :
    decodedEvents (copyBlock k) s = decodedEvents (copyBlock k) t ∧ (decodedEvents (copyBlock k) s).length ≤ 8 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := by rw [h.stack,g.stack,same.stack]
  have l := h.copyOK hi dst
  have r := g.copyOK (by rw [← same.req];exact hi) other
  rw [block_events _ _ h.aligned l.1 l.2,block_events _ _ g.aligned r.1 r.2,
    h.destination dst,g.destination other,sp,pc,same.stack,same.req]
  exact ⟨rfl,by change 4 ≤ 8;decide⟩

end Crypto.Kzg.BatchInverse.ARM64
