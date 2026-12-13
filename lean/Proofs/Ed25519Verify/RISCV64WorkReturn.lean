import Proofs.Ed25519Verify.RISCV64ScalarStage
import Proofs.Ed25519Verify.RISCV64FlagRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.Poly1305.RISCV64 (Op dataEvents savedBase)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem writeInData {code : List Op} {s : CPU} {e : List Access} {a : Access} {p : Addr}
    (seen : e ∈ observePolyCode code s) (op : a ∈ e) (writing : (memoryEvent a).writes p) :
    a ∈ dataEvents code s := by
  induction code generalizing s e with
  | nil => simp [observePolyCode] at seen
  | cons cmd rest ih =>
    rw [observePolyCode] at seen
    unfold dataEvents
    apply List.mem_append.mpr
    rcases List.mem_cons.mp seen with rfl | tail
    · left
      cases cmd with
      | core i =>
        cases i with
        | core j =>
          unfold Op.accesses Crypto.ChaCha20.RISCV64.Op.accesses Crypto.HMACSHA256.RISCV64.Op.accesses at op ⊢
          simp only [List.drop_succ_cons, List.drop_zero]
          rcases List.mem_cons.mp op with rfl | datum
          · cases writing
          · exact datum
        | addImmediateWord =>
          rcases List.mem_singleton.mp op with rfl
          cases writing
      | mul | sltu =>
        rcases List.mem_singleton.mp op with rfl
        cases writing
    · exact .inr (ih tail op)

theorem return_noWrite {s : CPU} {e : List Access} {a : Access} {p : Addr}
    (event : e ∈ observePolyCode restore s) (used : a ∈ e) :
    ¬(memoryEvent a).writes p := by
  intro w
  have seen := writeInData event used w
  rw [exitData] at seen
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp seen
  cases w

theorem key_noWrite {s : CPU} {e : List Access} {a : Access} {p : Addr}
    (event : e ∈ keyEvents s) (used : a ∈ e) :
    ¬(memoryEvent a).writes p := by
  intro w
  have seen := writeInData event used w
  have empty (ok : Bool) : ∀ u, dataEvents (keyGateCode ok) u = [] := by
    cases ok <;> intro u <;> rfl
  rw [empty] at seen
  exact List.not_mem_nil seen

theorem WorkCursor.saved {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin events now s}
    (c : WorkCursor q env tick m begin events now s) (atStart : Saved root begin) :
    Saved root s := by
  intro i
  apply Eq.trans _ (atStart i)
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let off := 8 * i.val + j.val
  have fit : off < 104 := by dsimp [off]; have := i.isLt; have := j.isLt; omega
  have ram : RAMWindow (savedArea root).base 104 := by
    rw [← savedSlice]
    exact c.stack.ram.offset (by decide) (by decide)
  have here := caller_region_contains_offset (savedArea root) ram.noWrap off fit
  have inFrame := Crypto.HMACSHA256.regionSlice_inside (rootFrame root) 1888 104
    c.stack.ram.noWrap (by change 1888 + 104 ≤ 2000; decide) _ (by rw [savedSlice]; exact here)
  apply c.run.kept (q.holdsWork _ inFrame)
  intro work
  rcases work with change | flag
  · have apart := Crypto.HMACSHA256.regionSlices_disjoint (rootFrame root) 0 1888 1888 104
      c.stack.ram.noWrap (by decide) (by change 1888 + 104 ≤ 2000; decide)
    apply apart
    refine ⟨change, ?_⟩
    rw [savedSlice]
    exact here
  · exact q.key.flagStack _ ⟨flag, inFrame⟩

theorem work_return {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s status}
    (c : WorkCursor q env tick m begin ev now s) (saved : Saved root begin)
    (pc : s.pc = base + 422#64) (ret : s.reg 10#5 = status) (board : ScalarBoard now) :
    ∃ next out,
      Progress (workScope root scope) env tick m begin (ev ++ observePolyCode restore s) next out ∧
      Returned root out status ∧
      (∀ p, scope.protected p → out.mem.cells p = s.mem.cells p) ∧
      (observePolyCode restore s).length = 15 := by
  have even : base.toNat % 2 = 0 := by have := q.key.caller.aligned; omega
  obtain ⟨next, out, step, returned, _⟩ := return_run c.wrapper q.holdsWorkText pc
    (by rw [pc]; exact even_add even 422 (by decide)) c.locals.1 (c.saved saved) ret q.returnEven c.platform
    (exitGrants c.stack c.locals q.holdsWork) env (tick + ev.length) now board c.run.state
  refine ⟨next, out, c.run.append step, returned, ?_, ?_⟩
  · intro p hold
    exact step.ran.keepsCell (.inl hold) (fun _ ev _ a => return_noWrite ev a)
  · rw [observePolyCode_length]
    decide +kernel

end Crypto.Ed25519.Verify.RISCV64
