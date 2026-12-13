import Proofs.Ed25519Verify.RISCV64KeyGateRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode observePolyCode_length)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment observed)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

theorem CallerInput.rootStack {base scope root text} (q : CallerInput base scope root text) : RootStack root root :=
  ⟨q.frame, q.stackAlign, q.space, q.stackRead, q.stackWrite⟩

theorem CallerInput.holdsWrapper {base scope root text} (q : CallerInput base scope root text) :
    ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i) :=
  fun i h => q.holds _ (q.wrapper _ (caller_region_contains_offset (rootText base) q.image.ram.noWrap i h))

theorem CallerInput.holdsFrame {base scope root text} (q : CallerInput base scope root text) :
    ∀ p, (rootFrame root).Contains p → scope.protected p := fun p h => .inr (q.ownsStack p h)

theorem restoreObserved {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observePolyCode restore s = observePolyCode restore t := by
  have common : PublicFlow [0,2] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact sp
  rw [show restore = restore.dropLast ++ [Crypto.Poly1305.RISCV64.scalar .ret 2] by decide +kernel]
  exact Crypto.Ed25519.PublicKey.RISCV64.scalarReturn_observedPublic common (by decide +kernel)

theorem savedFromBytes {root s out : CPU} {scope : BorrowScope} {base text}
    (q : CallerInput base scope root text) (saved : Saved root s)
    (same : ∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) : Saved root out := by
  intro i
  let address := Crypto.Poly1305.RISCV64.savedBase root + BitVec.ofNat 64 (8 * i.val)
  have byte (j : Nat) (hj : j < 8) : out.mem.read8 (address + BitVec.ofNat 64 j) =
      s.mem.read8 (address + BitVec.ofNat 64 j) := by
    dsimp only [address]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ram : RAMWindow (savedArea root).base 104 := by
      rw [← savedSlice]
      exact q.frame.offset (by decide) (by decide)
    have fit : 8 * i.val + j < 104 := by have := i.isLt; omega
    have here := caller_region_contains_offset (savedArea root) ram.noWrap _ fit
    have inside : (rootFrame root).Contains ((savedArea root).base + BitVec.ofNat 64 (8 * i.val + j)) := by
      apply Crypto.HMACSHA256.regionSlice_inside (rootFrame root) 1888 104 q.frame.noWrap (by change _ ≤ 2000; decide)
      simpa only [savedSlice] using here
    exact same _ (q.holdsFrame _ inside)
  have eq : out.mem.read64 address = s.mem.read64 address := by
    simp only [Arm64.Memory.read64, show address + 0#64 = address from BitVec.add_zero address,
      show out.mem.read8 address = s.mem.read8 address from by simpa only [BitVec.add_zero] using byte 0 (by decide),
      byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide),
      byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
  exact eq.trans (saved i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem invalid_key_run {base scope root s text}
    (q : CallerInput base scope root text)
    (stack : RootStack root s) (text' : CallerText image base extent s)
    (fixed : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + 72#64) (loc : Locals root s) (platform : KeepsPlatform root s)
    (invalid : s.reg 10#5 = 5#64) (saved : Saved root s) (returnEven : (root.reg 1#5).toNat % 2 = 0)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ mid next out, mid.pc = base + 422#64 ∧ Locals root mid ∧
      Progress scope env tick m s (keyEvents s ++ observePolyCode restore mid) next out ∧
      Returned root out 5#64 ∧
      (∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) ∧
      (keyEvents s ++ observePolyCode restore mid).length = 18 := by
  have even : base.toNat % 2 = 0 := by have := q.aligned; omega
  obtain ⟨afterGate, mid, front, l, regs, jump, status, memory⟩ :=
    key_gate_run text' q.holdsWrapper pc even loc env tick m board state
  have exitPC : mid.pc = base + 422#64 := by
    rw [jump, invalid]
    rfl
  have status' : mid.reg 10#5 = 5#64 := by rw [status, invalid]; rfl
  have textMid := text_after front text' q.holdsWrapper fixed
  have stackMid := stack.advance front q.holdsFrame
  have savedMid := savedFromBytes q saved memory
  obtain ⟨next, out, tail, returned, kept⟩ :=
    return_run textMid q.holdsWrapper exitPC (by rw [exitPC]; exact even_add even 422 (by decide)) l.1
      savedMid status' returnEven (fun r hf => (regs r hf).trans (platform r hf))
      (exitGrants stackMid l q.holdsFrame) env (tick + (keyEvents s).length) afterGate
      (board.of_system front.system) front.state
  refine ⟨mid, next, out, exitPC, l, front.append tail, returned, fun p hp => (kept p hp).trans (memory p hp), ?_⟩
  rw [List.length_append, observePolyCode_length, keyEvents, observePolyCode_length, invalid]
  decide +kernel

end Crypto.Ed25519.Verify.RISCV64
