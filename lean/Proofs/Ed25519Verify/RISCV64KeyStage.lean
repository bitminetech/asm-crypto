import Proofs.Ed25519Verify.RISCV64WorkReturn
import Proofs.Ed25519Verify.ChildComposition

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.PointDecode.RISCV64 (inputArea)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem WorkCursor.beginAt {base scope root text} {q : EntryInput base scope root text}
    {env tick m ev now s}
    (ran : Progress scope env tick m root ev now s) (loc : Locals root s)
    (platform : KeepsPlatform root s)
    (keep : ∀ p, scope.protected p → ¬(rootFrame root).Contains p → s.mem.cells p = root.mem.cells p) :
    WorkCursor q (q.workContained.environment env 0) (tick + ev.length) now s [] now s := by
  have textKept (i : Nat) (fit : i < extent) :
      s.mem.cells (base + BitVec.ofNat 64 i) = root.mem.cells (base + BitVec.ofNat 64 i) := by
    have here := q.key.caller.wrapper _ (caller_region_contains_offset (rootText base) q.key.caller.image.ram.noWrap i fit)
    exact keep _ (q.key.caller.holds _ here) (fun h => q.key.caller.codeApart _ ⟨h, here⟩)
  refine ⟨⟨.nil _ _ _, ran.state, fun _ _ => rfl, by simp⟩, loc, platform,
    q.key.caller.rootStack.advance ran q.key.caller.holdsFrame, ?_, fun p hold outside _ => keep p hold outside⟩
  refine ⟨?_, q.key.caller.image.ram, ?_, q.key.caller.image.length⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (textKept i (hi.trans_le q.key.caller.image.length)))).trans
      (q.key.caller.image.loaded i hi)
  · exact (canExec_cells_eq _ _ _ _ textKept).trans q.key.caller.image.exec

theorem WorkCursor.keyGate {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s}
    (c : WorkCursor q env tick m begin ev now s)
    (pc : s.pc = base + 72#64) (board : ScalarBoard now) :
    ∃ next out,
      WorkCursor q env tick m begin (ev ++ keyEvents s) next out ∧
      out.pc = base + (if s.reg 10#5 = 0#64 then 78#64 else 422#64) ∧
      out.reg 10#5 = (if s.reg 10#5 = 0#64 then 0#64 else 5#64) ∧
      (∀ p, scope.protected p → out.mem.cells p = s.mem.cells p) := by
  have even : base.toNat % 2 = 0 := by have := q.key.caller.aligned; omega
  obtain ⟨next, out, step, loc, platform, nextPC, status, _⟩ :=
    key_gate_run c.wrapper q.holdsWorkText pc even c.locals env (tick + ev.length) now board c.run.state
  exact ⟨next, out, c.advance step loc platform, nextPC, status,
    fun _ held => step.ran.keepsCell (.inl held) (fun _ ev _ a => key_noWrite ev a)⟩


theorem key_gate_pair {base scopeL scopeR s t text}
    {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre}
    (left : WorkCursor a envL tickL m beginL pre nowL l)
    (right : WorkCursor b envR tickR n beginR pre nowR r)
    (pcL : l.pc = base + 72#64) (pcR : r.pc = base + 72#64)
    (status : l.reg 10#5 = r.reg 10#5) (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR) :
    ∃ ev nextL nextR outL outR,
      WorkCursor a envL tickL m beginL (pre ++ ev) nextL outL ∧
      WorkCursor b envR tickR n beginR (pre ++ ev) nextR outR ∧
      outL.pc = base + (if l.reg 10#5 = 0#64 then 78#64 else 422#64) ∧
      outR.pc = base + (if r.reg 10#5 = 0#64 then 78#64 else 422#64) ∧
      outL.reg 10#5 = (if l.reg 10#5 = 0#64 then 0#64 else 5#64) ∧
      outR.reg 10#5 = (if r.reg 10#5 = 0#64 then 0#64 else 5#64) ∧
      (∀ p, scopeL.protected p → outL.mem.cells p = l.mem.cells p) ∧
      (∀ p, scopeR.protected p → outR.mem.cells p = r.mem.cells p) ∧ ev.length ≤ 3 := by
  obtain ⟨nextL, outL, curL, farL, statusL, cellsL⟩ := left.keyGate pcL boardL
  obtain ⟨nextR, outR, curR, farR, statusR, cellsR⟩ := right.keyGate pcR boardR
  rw [← keyEvents_eq (pcL.trans pcR.symm) status] at curR
  refine ⟨_, nextL, nextR, outL, outR, curL, curR, farL, farR, statusL, statusR, cellsL, cellsR, ?_⟩
  unfold keyEvents
  rw [Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
  cases (l.reg 10#5 == 0#64) <;> decide +kernel

end Crypto.Ed25519.Verify.RISCV64
