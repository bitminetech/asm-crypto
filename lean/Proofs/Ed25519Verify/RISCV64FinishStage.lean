import Proofs.Ed25519Verify.RISCV64AcceptPrefix
import Proofs.Ed25519Verify.RISCV64WorkReturn
import Proofs.Ed25519Verify.RISCV64FlagRun
import Proofs.RISCV64.SavedFrame

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Run Environment Contained)
open private read64_write64 from Proofs.RISCV64.SavedFrame

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem WorkCursor.flagWrite {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (origin : WriteArea (workScope root scope) begin (flagArea root)) :
    WriteArea (workScope root scope) s (flagArea root) := by
  refine ⟨q.key.flag.ram, fun _ => Or.inr, ?_⟩
  intro p hp
  have same := Run.keepsPermissions c.run.ran (.inr (origin.owns _ hp))
  have before := (allPerm_true_iff _ _ _ _).mp (origin.write p hp) 0 (by decide)
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  have ix : i = 0 := by omega
  simpa only [ix, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, same] using before

private theorem word_from_bytes {a b : Crypto.RISCV64.Memory} {p : Addr}
    (each : ∀ i : Fin 8, a.read8 (p + BitVec.ofNat 64 i.val) = b.read8 (p + BitVec.ofNat 64 i.val)) :
    a.read64 p = b.read64 p := by
  unfold Arm64.Memory.read64
  have oct (n : Nat) (h : n < 8) :
      a.read8 (p + BitVec.ofNat 64 n) = b.read8 (p + BitVec.ofNat 64 n) := each ⟨n,h⟩
  rw [oct 0 (by decide), oct 1 (by decide), oct 2 (by decide), oct 3 (by decide),
    oct 4 (by decide), oct 5 (by decide), oct 6 (by decide), oct 7 (by decide)]

theorem flag_stage_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (block : FlagBlock) (pcL : l.pc = base + BitVec.ofNat 64 block.localBlock.offset)
    (pcR : r.pc = base + BitVec.ofNat 64 block.localBlock.offset) (same : SamePublic a b)
    (originL : WriteArea (workScope s scopeL) beginL (flagArea s))
    (originR : WriteArea (workScope t scopeR) beginR (flagArea t))
    (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + 422#64 ∧ outR.pc = base + 422#64 ∧ outL.reg 10#5 = 0#64 ∧ outR.reg 10#5 = 0#64 ∧
      outL.mem.read64 (s.reg 13#5) = block.value l ∧ outR.mem.read64 (t.reg 13#5) = block.value r ∧
      ev.length ≤ 5 := by
  have even : base.toNat % 2 = 0 := by have := a.key.caller.aligned; omega
  obtain ⟨nextL, outL, runL, farL, valL, locL, gpL, memL⟩ :=
    flag_run block left.wrapper a.holdsWorkText pcL even left.locals (left.flagWrite originL) a.flagAligned
      envL (tickL + pre.length) nowL boardL left.run.state
  obtain ⟨nextR, outR, runR, farR, valR, locR, gpR, memR⟩ :=
    flag_run block right.wrapper b.holdsWorkText pcR even right.locals (right.flagWrite originR) b.flagAligned
      envR (tickR + pre.length) nowR boardR right.run.state
  have matchedFlag := localEvents_eq block.localBlock (pcL.trans pcR.symm)
    (by rw [left.locals.1, right.locals.1, same.decode.stack])
    (left.locals.2.2.2.1.trans (same.signature.trans right.locals.2.2.2.1.symm))
    (left.locals.2.2.2.2.trans (same.flag.trans right.locals.2.2.2.2.symm))
  rw [← matchedFlag] at runR
  have word {sc : BorrowScope} {root before after : CPU} (a : WriteArea sc before (flagArea root))
      (bytes : ∀ p, sc.protected p →
        after.mem.read8 p = (before.mem.write64 (flagArea root).base (block.value before)).read8 p) :
      after.mem.read64 (root.reg 13#5) = block.value before := by
    apply Eq.trans _ (read64_write64 before.mem (root.reg 13#5) (block.value before))
    apply word_from_bytes
    intro i
    exact bytes _ (.inr (a.owns _ (caller_region_contains_offset _ a.ram.noWrap i.val i.isLt)))
  refine ⟨_, nextL, nextR, outL, outR, left.advance runL locL gpL, right.advance runR locR gpR,
    farL, farR, valL, valR, word (left.flagWrite originL) memL, word (right.flagWrite originR) memR, ?_⟩
  rw [observePolyCode_length]
  cases block <;> decide +kernel


theorem work_return_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre} {statusL statusR : Addr}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (savedL : Saved s beginL) (savedR : Saved t beginR)
    (pcL : l.pc = base + 422#64) (pcR : r.pc = base + 422#64)
    (retL : l.reg 10#5 = statusL) (retR : r.reg 10#5 = statusR)
    (same : SamePublic a b) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      Progress (workScope s scopeL) envL tickL m beginL (pre ++ ev) nextL outL ∧
      Progress (workScope t scopeR) envR tickR n beginR (pre ++ ev) nextR outR ∧
      Returned s outL statusL ∧ Returned t outR statusR ∧
      outL.mem.read64 (s.reg 13#5) = l.mem.read64 (s.reg 13#5) ∧
      outR.mem.read64 (t.reg 13#5) = r.mem.read64 (t.reg 13#5) ∧
      (∀ p, scopeL.protected p → ¬(rootFrame s).Contains p → ¬(flagArea s).Contains p →
        outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(rootFrame t).Contains p → ¬(flagArea t).Contains p →
        outR.mem.cells p = t.mem.cells p) ∧ ev.length = 15 ∧
      (∀ p, scopeL.protected p → outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, scopeR.protected p → outR.mem.cells p = r.mem.cells p) := by
  obtain ⟨nextL, outL, runL, valL, memL, lenL⟩ := work_return left savedL pcL retL boardL
  obtain ⟨nextR, outR, runR, valR, memR, _⟩ := work_return right savedR pcR retR boardR
  have flow : Crypto.Poly1305.RISCV64.PublicFlow [0,2] l r := by
    refine ⟨pcL.trans pcR.symm, ?_⟩
    intro rr h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero l).trans (Crypto.RISCV64.reg_zero r).symm
    · change l.reg 2#5 = r.reg 2#5
      rw [left.locals.1, right.locals.1, same.decode.stack]
  have matched : observePolyCode restore l = observePolyCode restore r := by
    rw [show restore = restore.dropLast ++ [Crypto.Poly1305.RISCV64.scalar .ret 2] by decide +kernel]
    exact Crypto.Ed25519.PublicKey.RISCV64.scalarReturn_observedPublic flow (by decide +kernel)
  rw [← matched] at runR
  have read {ambient : BorrowScope} {root before after : CPU} (flag : WriteArea ambient root (flagArea root))
      (preserve : ∀ p, ambient.protected p → after.mem.cells p = before.mem.cells p) :
      after.mem.read64 (root.reg 13#5) = before.mem.read64 (root.reg 13#5) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    exact preserve _ (.inr (flag.owns _ (caller_region_contains_offset _ flag.ram.noWrap i.val i.isLt)))
  exact ⟨_, nextL, nextR, outL, outR, runL, runR, valL, valR, read a.key.flag memL, read b.key.flag memR,
    fun p h st fl => (memL p h).trans (left.fixed p h st fl),
    fun p h st fl => (memR p h).trans (right.fixed p h st fl), lenL, memL, memR⟩

end Crypto.Ed25519.Verify.RISCV64
