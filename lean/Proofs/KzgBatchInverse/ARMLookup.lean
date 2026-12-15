import Proofs.KzgBatchInverse.ARMDescend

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



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t b v u w : State} {i : Nat} {pre x inv : Fr}
  {es fs : List InstructionObservation}

theorem previous_pair (same : Public c d) (h : Cursor c (i+1) 200 s) (g : Cursor d (i+1) 200 b)
    (hi : i < c.req.count) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ 6 ∧ Passed c i 208 s u es ∧ Passed d i 208 b w es := by
  have p := h.back_more hi
  have q := g.back_more (by rw [← same.req];exact hi)
  obtain ⟨eq,len⟩ := h.back_public g same
  have l := p.regs.decrease
  have r := q.regs.decrease
  obtain ⟨de,n⟩ := p.regs.decrease_public q.regs same
  have right := q.path.append r.path
  rw [← eq,← de] at right
  exact ⟨_,_,_,by rw [List.length_append];exact Nat.add_le_add len n,
    ⟨p.path.append l.path,l.regs,l.mem.trans p.mem⟩,⟨right,r.regs,r.mem.trans q.mem⟩⟩

structure SlotPair (c : Context) (i : Nat) (s t : State) : Prop where
  regs : Cursor c i 216 t
  slots : Addressed c i t
  mem : view t = view s

theorem select_pair (same : Public c d) (h : Cursor c (i+1) 200 s) (g : Cursor d (i+1) 200 b)
    (hi : i < c.req.count) :
    ∃ u w, ∃ es : List InstructionObservation, c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 10 ∧
      SlotPair c i s u ∧ SlotPair d i b w := by
  obtain ⟨t,v,es,len,p,q⟩ := previous_pair same h g hi
  obtain ⟨eq,n⟩ := p.regs.findBack_public q.regs same
  obtain ⟨l,a⟩ := p.regs.findBack
  obtain ⟨r,z⟩ := q.regs.findBack
  have right := r.path
  rw [← eq] at right
  exact ⟨_,_,_,p.path.append l.path,q.path.append right,by rw [List.length_append];exact Nat.add_le_add len n,
    ⟨l.regs,a,l.mem.trans p.mem⟩,⟨r.regs,z,r.mem.trans q.mem⟩⟩

structure Backward (c : Context) (i : Nat) (x : Fr) (s t : State) : Prop where
  regs : Cursor c i (if encodeValue x = 0 then 256 else 272) t
  slots : Addressed c i t
  mem : view t = view s

theorem backward_pair (same : Public c d) (a : (engine c).Up i pre x inv s)
    (z : (engine d).Up i pre x inv b) :
    ∃ u w, ∃ es : List InstructionObservation, c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 20 ∧
      Backward c i x s u ∧ Backward d i x b w := by
  obtain ⟨t,v,es,p,q,bound,h,g⟩ := select_pair (i := i) same a.regs z.regs a.active
  have va : residue (view t) (slot c.req.source i).base = encodeValue x := by rw [h.mem];exact a.inputValue
  have vz : residue (view v) (slot d.req.source i).base = encodeValue x := by rw [g.mem];exact z.inputValue
  obtain ⟨eq,len⟩ := h.regs.branchBack_public g.regs same a.active h.slots.input g.slots.input va vz
  obtain ⟨l,lp⟩ := h.regs.branchBack a.active h.slots.input h.slots.output va
  obtain ⟨r,rp⟩ := g.regs.branchBack z.active g.slots.input g.slots.output vz
  have right := r.path
  rw [← eq] at right
  exact ⟨_,_,_,p.append l.path,q.append right,by rw [List.length_append];exact Nat.add_le_add bound len,
    ⟨l.regs,lp,l.mem.trans h.mem⟩,⟨r.regs,rp,r.mem.trans g.mem⟩⟩

end Crypto.Kzg.BatchInverse.ARM64
