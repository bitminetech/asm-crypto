import Proofs.KzgBatchInverse.RISCVRegisters

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



structure Launch (c : Context) (k : Site) (i : Nat) (s t : CPU) : Prop where
  cursor : Cursor c i (startPC k) s
  entry : Entered c.base k s t
  walked : ∃ es, c.Path s es t

variable {c : Context} {s t u : CPU} {i : Nat} {k : Site} {es : List (List Access)}

namespace Launch

theorem link_value (h : Launch c k i s t) : t.reg 1#5 = link c.base k := h.entry.returnPC

theorem stack (h : Launch c k i s t) : t.reg 2#5 = c.frame.low := by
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
  refine ⟨⟨?_,done.dest.trans (e.dest.trans r.dest),done.source.trans (e.source.trans r.source),
    done.count.trans (e.count.trans r.count),done.index.trans (e.index.trans r.index)⟩,
    active,done.pc.trans h.link_value⟩
  rw [done.stack,h.stack]

theorem keep (h : Launch c k i s t) (done : ChildReturn t u) (l : Addressed c i s) : Addressed c i u :=
  ⟨done.input.trans (h.entry.input.trans l.input),done.output.trans (h.entry.output.trans l.output)⟩

theorem inverse (h : Launch c .invert i s t) : Inversion.Support c.req c.frame c.inv t := by
  have z := h.ready
  apply z.tables.admit
  exact ⟨z.layout,Nat.le_refl _,h.stack,by rw [h.link_value];exact z.link_aligned _,
    fun p hp => z.read p (.inr (.inr hp)),fun p hp => z.write p (.inl hp),
    h.entry.pc,by change t.reg 10#5 = _;rw [h.entry.first,h.cursor.stack];rfl,by change t.reg 11#5 = _;rw [h.entry.second,h.cursor.stack];rfl⟩

theorem multiply (h : Launch c k i s t) (siteOK : k ≠ .invert) :
    Multiply.Support c.req c.frame c.mul t := by
  have z := h.ready
  have pc : t.pc = c.mul := by
    rw [h.entry.pc]
    cases k <;> first | contradiction | rfl
  rw [← c.target] at pc ⊢
  apply Multiply.admit z.tables
  exact ⟨z.layout,pc,h.stack,by change 80 ≤ 288;decide,by change (t.reg 1#5).toNat % 2 = 0;rw [h.link_value];exact z.link_aligned _,
    z.suffix,z.read,fun p hp => z.write p (.inl hp)⟩

end Launch
end Crypto.Kzg.BatchInverse.RISCV64
