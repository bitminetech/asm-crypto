import Proofs.KzgBatchInverse.ARMPosition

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

structure Cached (c : Context) (i : Nat) (s t : State) : Prop where
  cursor : Cursor c i 108 t
  input : t.readReg64 .x23 = (slot c.req.source i).base
  stored : Stored (slot c.req.dest i) (view s) (view t) (residue (view s) c.frame.product.base)

variable {c d : Context} {s t u v : State} {i : Nat}

theorem Cursor.cacheOK (h : Cursor c i 92 s) (hi : i < c.req.count)
    (dst : s.readReg64 .x9 = (slot c.req.dest i).base) :
    ReadBlock s.mem s.sp ∧ WriteBlock s.mem (s.readReg64 .x9) := by
  rw [h.stack,dst]
  exact ⟨h.ready.readable h.layout.product,h.ready.writable (h.layout.output hi)
    (fun p hp => .inr (h.layout.valid.writes hi p hp))⟩

theorem Cursor.cache (h : Cursor c i 92 s) (hi : i < c.req.count)
    (source : s.readReg64 .x23 = (slot c.req.source i).base)
    (dst : s.readReg64 .x9 = (slot c.req.dest i).base) :
    c.Path s (decodedEvents savePrefix s) (runDecoded savePrefix s) ∧ Cached c i s (runDecoded savePrefix s) := by
  have z := h.cacheOK hi dst
  have eff := prefix_effect s h.aligned z.1 z.2 (by rw [h.stack];exact h.layout.product.valid)
    (by rw [dst];exact (h.layout.output hi).valid) (by rw [h.stack,dst];exact (h.layout.emit hi).first)
  have path : c.Path s (decodedEvents savePrefix s) (prefixed s) := by
    rw [← eff]
    exact segment cache_checked h.pc h.ready.code (by rw [eff];exact h.live)
  have store : Stored (slot c.req.dest i) (view s) (view (prefixed s)) (residue (view s) c.frame.product.base) := by
    change Stored _ s.mem (writeLimbs s.mem (s.readReg64 .x9) (readLimbs s.mem s.sp)) _
    rw [h.stack,dst]
    exact stored_limbs s.mem _ (h.layout.output hi).valid rfl _
  rw [eff]
  refine ⟨path,⟨⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩,
    h.active.output path (store.output h.layout.valid hi).2.2,?_⟩,source,store⟩
  change s.pc + 16#64 = _
  rw [h.pc,BitVec.add_assoc];rfl

theorem Cursor.cache_public (h : Cursor c i 92 s) (g : Cursor d i 92 t)
    (same : Public c d) (hi : i < c.req.count)
    (dst : s.readReg64 .x9 = (slot c.req.dest i).base)
    (other : t.readReg64 .x9 = (slot d.req.dest i).base) :
    decodedEvents savePrefix s = decodedEvents savePrefix t ∧ (decodedEvents savePrefix s).length ≤ 8 := by
  have l := h.cacheOK hi dst
  have r := g.cacheOK (by rw [← same.req];exact hi) other
  rw [prefix_events _ h.aligned l.1 l.2,prefix_events _ g.aligned r.1 r.2,
    dst,other,h.pc,g.pc,h.stack,g.stack,same.base,same.stack,same.req]
  exact ⟨rfl,by change 4 ≤ 8;decide⟩

theorem cache_pair (same : Public c d) (hi : i < c.req.count)
    (h : Cursor c i 84 s) (g : Cursor d i 84 t) :
    ∃ u v, ∃ es : List InstructionObservation, c.Path s es u ∧ d.Path t es v ∧ es.length ≤ 12 ∧
      Cached c i s u ∧ Cached d i t v := by
  have ⟨p,px,py⟩ := h.findFront
  have ⟨q,qx,qy⟩ := g.findFront
  have ⟨sp,lp⟩ := h.findFront_public g same
  have ⟨sc,lc⟩ := p.regs.cache_public q.regs same hi py qy
  have ⟨l,a⟩ := p.regs.cache hi px py
  have ⟨r,b⟩ := q.regs.cache (by rw [← same.req];exact hi) qx qy
  have right := q.path.append r
  rw [← sp,← sc] at right
  refine ⟨_,_,_,p.path.append l,right,?_,⟨a.cursor,a.input,?_⟩,⟨b.cursor,b.input,?_⟩⟩
  · rw [List.length_append];exact Nat.add_le_add lp lc
  · rw [← p.mem];exact a.stored
  · rw [← q.mem];exact b.stored

end Crypto.Kzg.BatchInverse.ARM64
