import Proofs.KzgDomain.Qualified.RISCVSecondEntry

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (canExec_cells_eq caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (within_scope ScopedPermissions)
open Crypto.Keccak256 (byteLength)

structure SecondCall {base : Addr} {s mid : CPU} (c : Invocation base s) (env : Environment base s)
    (tick : Nat) (m : Machine) (events : List (List Access)) (actual : Machine) (out : CPU) : Prop where
  ran : SailWrapper env.schedule tick m mid events actual out
  alive : StateAgrees actual out
  system : SystemRegistersAgree m actual
  agree : BorrowAgreement (scope base s).protected (reversalEntry base mid) out
  nativeTrace : events = Crypto.X25519.Invert.RISCV64.observations reversalFragment mid
  accesses : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)

theorem FirstCall.second_call {base : Addr} {s start mid : CPU} {c : Invocation base s} {env : Environment base s}
    {before roots : List (List Access)} {m rootMachine : Machine}
    (first : FirstCall c env before m start) (root : RootsRun c env before m start roots rootMachine mid) :
    ∃ events actual out, SecondCall (mid := mid) c env (before.length + roots.length) rootMachine events actual out := by
  have path := first.second_replay root
  have after (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      mid.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    first.fixed_after_roots root _ (.inl (caller_region_contains_offset _ c.codeValid j fit))
  have loaded : Loaded (images base) mid.mem := by
    constructor
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (after j (by omega)))).trans (c.parent_loaded.bytes () j fit)
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      have cells := after j (by omega)
      change (((mid.mem.perm (base + BitVec.ofNat 64 j)).w && !(mid.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, cells]
      exact c.parent_loaded.readOnly () j fit
  have trace : Crypto.X25519.Invert.RISCV64.observations reversalFragment mid =
      [[Access.fetch (base + 44#64) 2], [Access.fetch (base + 46#64) 4],
       [Access.fetch (base + 50#64) 4], [Access.fetch (base + 54#64) 4],
       [Access.fetch (base + 58#64) 4], [Access.fetch (base + 62#64) 4]] := by
    change [[Access.fetch mid.pc 2], [Access.fetch (mid.pc + 2#64) 4],
      [Access.fetch (mid.pc + 2#64 + 4#64) 4], [Access.fetch (mid.pc + 2#64 + 4#64 + 4#64) 4],
      [Access.fetch (mid.pc + 2#64 + 4#64 + 4#64 + 4#64) 4],
      [Access.fetch (mid.pc + 2#64 + 4#64 + 4#64 + 4#64 + 4#64) 4]] = _
    rw [root.middle_arguments.1]
    simp only [BitVec.add_assoc]
    rfl
  have fetchScope (off count : Nat) (fits : off + count ≤ byteLength riscvInstructions) :
      CallAccess (scope base s) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) count)) := by
    refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
    rintro p ⟨j, inside, rfl⟩
    change j < count at inside
    change (scope base s).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapper_held (off + j) (by omega)
  have access : ∀ e ∈ Crypto.X25519.Invert.RISCV64.observations reversalFragment mid, ∀ a ∈ e,
      CallAccess (scope base s) (memoryEvent a) := by
    rw [trace]
    intro e hit a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 44 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 46 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 50 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 54 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 58 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 62 4 (by decide +kernel)
  obtain ⟨out, ran, agreement⟩ := path.scheduled env.schedule (before.length + roots.length) (BorrowAgreement.refl _ _)
    (fun event seen a member => within_scope (access event seen a member))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside; omega))
  have placed : ChunkCodePlacement riscvInstructions base mid.mem :=
    ⟨env.parentPlacement.window, (canExec_cells_eq _ _ _ _ after).trans env.parentPlacement.executable,
      env.parentPlacement.packed⟩
  obtain ⟨actual, positive, agreed, stable⟩ := scheduled_wrapper_sail ran loaded placed c.wrapper_held env.ram access
    (env.board.of_system (first.stable.trans root.stable)) root.alive
  exact ⟨_, actual, out, positive, agreed, stable, agreement, rfl, access⟩

end Crypto.Kzg.Domain.Qualified.RISCV64
