import Proofs.KzgBatchInverse.X86Registers

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



structure Launch (c : Context) (k : Site) (i : Nat) (s t : Cpu) : Prop where
  cursor : Cursor c i (startPC k) s
  entry : Entered c.adx c.base k s t
  walked : ∃ es, c.Path s es t

variable {c : Context} {s t u : Cpu} {i : Nat} {k : Site} {es : List (Event)}

namespace Launch

theorem link_value (h : Launch c k i s t) : t.mem.readSize .q (t.regs.get .rsp) = link c.base k := by
  rw [h.entry.mem,h.entry.stack,Crypto.X86_64.read64_write64]

theorem stack (h : Launch c k i s t) : t.regs.get .rsp = c.frame.low - 8#64 := by
  rw [h.entry.stack,h.cursor.stack]

theorem local_store (h : Launch c k i s t) : Outside c.frame.callee (view s) (view t) := by
  have g := Scratch.link h.cursor.layout.good (by change 8 ≤ 208;decide)
  intro p hp
  unfold view
  rw [h.entry.mem,h.cursor.stack,Crypto.X86_64.byteView_write64]
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ g.valid p (fun hit => hp (g.inside p hit)))

theorem active (h : Launch c k i s t) : Active c t := by
  have g := h.cursor.layout.good.isolated
  exact h.cursor.active.stack h.walked.choose_spec h.local_store g.1 g.2.2.2

theorem ready (h : Launch c k i s t) : Ready c t := h.active.ready

theorem field (h : Launch c k i s t) {b : Region} {v : EthLib.Cryptography.Bls.Fr}
    (effect : FieldCall c.frame b (view t) (view u) v) :
    FieldCall c.frame b (view s) (view u) v :=
  ⟨effect.result,fun p hp hq => (effect.unchanged p hp hq).trans (h.local_store p hp)⟩

theorem resume (h : Launch c k i s t) (done : ChildReturn t u) (active : Active c u) :
    Cursor c i (site k + 5) u := by
  have e := h.entry
  have r := h.cursor
  refine ⟨⟨done.live,?_,done.dest.trans (e.dest.trans r.dest),done.source.trans (e.source.trans r.source),
    done.count.trans (e.count.trans r.count),done.index.trans (e.index.trans r.index)⟩,
    active,done.pc.trans h.link_value⟩
  rw [done.stack,h.stack];bv_omega

theorem keep (h : Launch c k i s t) (done : ChildReturn t u) (l : Addressed c i s) : Addressed c i u :=
  ⟨done.input.trans (h.entry.input.trans l.input),done.output.trans (h.entry.output.trans l.output)⟩

theorem inverse (h : Launch c .invert i s t) : Inversion.Support c.req c.frame c.inv c.auth t := by
  have z := h.ready
  apply z.tables.admit
  exact ⟨z.layout,Nat.le_refl _,h.stack,h.entry.live.trans h.cursor.live,
    by rw [h.link_value];exact z.link_canonical _,fun p hp => z.read p (.inr (.inr hp)),
    fun p hp => z.write p (.inl hp),h.entry.pc,by rw [h.entry.first,h.cursor.stack];rfl,
    by rw [h.entry.second,h.cursor.stack];rfl⟩

theorem multiply (h : Launch c k i s t) (siteOK : k ≠ .invert) :
    Multiply.Support c.req c.frame c.mul c.auth t := by
  have z := h.ready
  have pc : t.rip = c.mul := by
    rw [h.entry.pc]
    cases k <;> first | contradiction | rfl
  rw [← c.target] at pc ⊢
  apply Multiply.admit z.tables
  exact ⟨z.layout,pc,h.stack,by change 48 ≤ 208;decide,h.entry.live.trans h.cursor.live,
    by rw [h.link_value];exact z.link_canonical _,z.rights.separate,z.pool,z.read,fun p hp => z.write p (.inl hp)⟩

end Launch
end Crypto.Kzg.BatchInverse.X86_64
