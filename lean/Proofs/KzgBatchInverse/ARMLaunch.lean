import Proofs.KzgBatchInverse.ARMRegisters

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



structure Launch (c : Context) (k : Site) (i : Nat) (s t : State) : Prop where
  cursor : Cursor c i (startPC k) s
  entry : Entered c.base k s t
  walked : ∃ es, c.Path s es t

variable {c : Context} {s t u : State} {i : Nat} {k : Site} {es : List (InstructionObservation)}

namespace Launch

theorem link_value (h : Launch c k i s t) : t.readReg64 .lr = link c.base k := h.entry.returnPC

theorem stack (h : Launch c k i s t) : t.sp = c.frame.low := by
  rw [h.entry.stack,h.cursor.stack]

theorem local_store (h : Launch c k i s t) : Outside c.frame.callee (view s) (view t) := by
  unfold view
  rw [h.entry.mem]
  exact .refl _ _

theorem active (h : Launch c k i s t) : Active c t := by
  have g := h.cursor.layout.good.isolated
  exact h.cursor.active.stack h.walked.choose_spec h.local_store g.1 g.2.2.2

theorem ready (h : Launch c k i s t) : Ready c t := h.active.ready

theorem field (h : Launch c k i s t) {b : Region} {v : EthLib.Cryptography.Bls.Fr}
    (effect : FieldCall c.frame b (view t) (view u) v) :
    FieldCall c.frame b (view s) (view u) v :=
  ⟨effect.result,fun p hp hq => (effect.unchanged p hp hq).trans (h.local_store p hp)⟩

theorem resume (h : Launch c k i s t) (done : ChildReturn t u) (active : Active c u) :
    Cursor c i (site k + 4) u := by
  have e := h.entry
  have r := h.cursor
  refine ⟨⟨done.live,?_,done.dest.trans (e.dest.trans r.dest),done.source.trans (e.source.trans r.source),
    done.count.trans (e.count.trans r.count),done.index.trans (e.index.trans r.index)⟩,
    active,done.pc.trans h.link_value⟩
  rw [done.stack,h.stack]

theorem keep (h : Launch c k i s t) (done : ChildReturn t u) (l : Addressed c i s) : Addressed c i u :=
  ⟨done.input.trans (h.entry.input.trans l.input),done.output.trans (h.entry.output.trans l.output)⟩

theorem inverse (h : Launch c .invert i s t) : Inversion.Support c.req c.frame c.inv t := by
  have z := h.ready
  apply z.tables.admit
  have align : t.spAligned = true := by
    apply beq_iff_eq.mpr
    rw [h.stack]
    exact mask_of_aligned _ z.layout.stack
  have saved : (t.sp-96#64) &&& 15#64 = 0#64 := by
    rw [h.stack]
    apply mask_of_aligned
    have := z.layout.stack
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  exact ⟨z.layout,Nat.le_refl _,h.stack,h.entry.live.trans h.cursor.live,align,saved,
    by rw [h.link_value];exact z.link_aligned _,fun p hp => z.read p (.inr (.inr hp)),
    fun p hp => z.write p (.inl hp),h.entry.pc,by rw [h.entry.first,h.cursor.stack];rfl,
    by rw [h.entry.second,h.cursor.stack];rfl⟩

theorem multiply (h : Launch c k i s t) (siteOK : k ≠ .invert) :
    Multiply.Support c.req c.frame c.mul t := by
  have z := h.ready
  have pc : t.pc = c.mul := by
    rw [h.entry.pc]
    cases k <;> first | contradiction | rfl
  rw [← c.target] at pc ⊢
  apply Multiply.admit z.tables
  have align : t.spAligned = true := by
    apply beq_iff_eq.mpr
    rw [h.stack]
    exact mask_of_aligned _ z.layout.stack
  exact ⟨z.layout,pc,h.stack,h.entry.live.trans h.cursor.live,align,by rw [h.link_value];exact z.link_aligned _,
    z.read,fun p hp => z.write p (.inl hp)⟩

end Launch
end Crypto.Kzg.BatchInverse.ARM64
