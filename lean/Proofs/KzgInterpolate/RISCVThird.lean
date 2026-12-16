import Proofs.KzgInterpolate.RISCVData

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent reg_put)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (near_call_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.Keccak256 (byteLength)

def fftEntry (base : Addr) (s : CPU) := fftCall.step (fftReady base s)

theorem fft_entry_edge {base : Addr} {s : CPU} (pc : s.pc = base + 70#64) :
    (fftEntry base s).pc = fftBase base ∧ (fftEntry base s).reg 1#5 = base + 94#64 ∧
      (fftEntry base s).mem = s.mem := by
  have site : (fftReady base s).pc = base + BitVec.ofNat 64 riscvFftCall := by
    change s.pc + 20#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  exact fft_edge site


theorem fft_entry_arguments (base : Addr) (s : CPU) :
    (fftEntry base s).reg 2#5 = s.reg 2#5 ∧ (fftEntry base s).reg 10#5 = s.reg 9#5 ∧
      (fftEntry base s).reg 11#5 = inputAddress base riscvReversalOrderDelta ∧
      (fftEntry base s).reg 12#5 = s.reg 18#5 ∧
      (fftEntry base s).reg 13#5 = inputAddress base riscvInverseDelta := by
  have keeps (r : Reg) (other : r ≠ 1#5) :
      (fftEntry base s).reg r = (fftReady base s).reg r := by
    rw [fftEntry, fftCall, near_call_reg, reg_put, if_neg other]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero _).symm
    · rfl
  rw [keeps 2#5 (by decide),keeps 10#5 (by decide),keeps 11#5 (by decide),
      keeps 12#5 (by decide),keeps 13#5 (by decide)]
  simp (config := {decide := true}) only [fftReady, Crypto.RISCV64.reg_advance, reg_put, if_pos, if_neg]

structure ThirdCall {base : Addr} {s mid : CPU} (c : Invocation base s) (env : Environment base s)
    (tick : Nat) (m : Machine) (events : List (List Access)) (actual : Machine) (out : CPU) : Prop where
  ran : SailWrapper env.schedule tick m mid events actual out
  alive : StateAgrees actual out
  system : SystemRegistersAgree m actual
  agree : BorrowAgreement (scope base s).protected (fftEntry base mid) out
  nativeTrace : events = Crypto.X25519.Invert.RISCV64.observations fftFragment mid
  accesses : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)

section
variable {base : Addr} {s start mid entry reversed : CPU} {c : Invocation base s} {env : Environment base s}
  {firstEvents rootEvents callEvents bitEvents : List (List Access)} {m mRoot mCall mBit : Machine}
  (first : FirstCall c env firstEvents m start) (root : RootsRun c env firstEvents m start rootEvents mRoot mid)
  (second : SecondCall (mid := mid) c env (firstEvents.length + rootEvents.length) mRoot callEvents mCall entry)
  (bit : ReversalRun first root second bitEvents mBit reversed)


include first root second bit

theorem ReversalRun.buffers :
    reversed.reg 9#5 = s.reg 10#5 ∧ reversed.reg 18#5 = s.reg 12#5 := by
  have h9 : (reversalEntry base mid).reg 9#5 = mid.reg 9#5 := by
    rw [reversalEntry, reversalCall, near_call_reg, reg_put, if_neg (by decide : (9#5 : Reg) ≠ 1#5)]
    simp (config := {decide := true}) only [reversalReady, Crypto.RISCV64.reg_advance, reg_put, if_neg]
  have h18 : (reversalEntry base mid).reg 18#5 = mid.reg 18#5 := by
    rw [reversalEntry, reversalCall, near_call_reg, reg_put, if_neg (by decide : (18#5 : Reg) ≠ 1#5)]
    simp (config := {decide := true}) only [reversalReady, Crypto.RISCV64.reg_advance, reg_put, if_neg]
  have table : (rootEntry base s).reg 18#5 = s.reg 12#5 := by
    rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (18#5 : Reg) ≠ 1#5)]
    simp (config := {decide := true}) only [rootsReady, Crypto.RISCV64.reg_advance, reg_put, if_pos, if_neg]
  exact ⟨(bit.result.saved 9#5 (by decide)).trans ((second.register_eq 9#5).trans
    (h9.trans root.middle_arguments.2.2)),
    (bit.result.saved 18#5 (by decide)).trans ((second.register_eq 18#5).trans
    (h18.trans ((root.result.saved ⟨3,by decide⟩).trans table)))⟩

theorem ReversalRun.fixed (p : Addr) (hit : fixedRegion base s p) :
    reversed.mem.cells p = s.mem.cells p :=
  (bit.kept p (.inl hit) (fun q => c.polyFixed p q hit)).trans
    ((second.cell_eq root p (.inl hit)).trans (first.fixed_after_roots root _ hit))

theorem ReversalRun.third_replay :
    Replay (images base) reversed (observations fftFragment reversed) (fftEntry base reversed) := by
  have code : Loaded (images base) reversed.mem := by
    constructor
    · rintro ⟨⟩ j fits
      change UInt8.ofBitVec (reversed.mem.read8 (base + BitVec.ofNat 64 j)) = _
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) := .inl
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (bit.fixed first root second _ fixedHeld))).trans
        (c.parent_loaded.bytes () j fits)
    · rintro ⟨⟩ j fits
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) := .inl
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      have eq := bit.fixed first root second _ fixedHeld
      change (((reversed.mem.perm (base + BitVec.ofNat 64 j)).w && !(reversed.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, eq]
      exact c.parent_loaded.readOnly () j fits
  have executable : CodeGrants riscvInstructions base reversed := by
    refine ⟨c.wrapperAlign, ?_⟩
    apply (canExec_cells_eq _ _ _ _ (fun j fits => bit.fixed first root second _ (.inl
      (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions + 2; omega))))).trans
    exact c.wrapper_exec.executable
  have pc : reversed.pc = base + BitVec.ofNat 64 (riscvReversalCall + 4) := (bit.arguments first root second).1
  have rights : DataGrants fftFragment reversed := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  rw [fftEntry, ← fft_fragment_exec base reversed (bit.arguments first root second).1]
  exact fragment_replay (r := ()) (exact_fragments base).2.2.1 pc code executable rights

theorem ReversalRun.third_call :
    ∃ events actual out, ThirdCall (mid := reversed) c env
      (firstEvents.length + rootEvents.length + callEvents.length + bitEvents.length) mBit events actual out := by
  have path := bit.third_replay first root second
  have after (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      reversed.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    bit.fixed first root second _ (.inl (caller_region_contains_offset _ c.codeValid j fit))
  have loaded : Loaded (images base) reversed.mem := by
    constructor
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (after j (by omega)))).trans (c.parent_loaded.bytes () j fit)
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      have cells := after j (by omega)
      change (((reversed.mem.perm (base + BitVec.ofNat 64 j)).w && !(reversed.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, cells]
      exact c.parent_loaded.readOnly () j fit
  have trace : Crypto.X25519.Invert.RISCV64.observations fftFragment reversed =
      [[Access.fetch (base + 70#64) 2],
       [Access.fetch (base + 72#64) 4],
       [Access.fetch (base + 76#64) 4],
       [Access.fetch (base + 80#64) 2],
       [Access.fetch (base + 82#64) 4],
       [Access.fetch (base + 86#64) 4],
       [Access.fetch (base + 90#64) 4]] := by
    change [[Access.fetch (reversed.pc) 2],
      [Access.fetch (reversed.pc + 2#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64) 2],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64 + 2#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64 + 2#64 + 4#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64 + 2#64 + 4#64 + 4#64) 4]] = _
    rw [(bit.arguments first root second).1]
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
  have access : ∀ e ∈ Crypto.X25519.Invert.RISCV64.observations fftFragment reversed, ∀ a ∈ e,
      CallAccess (scope base s) (memoryEvent a) := by
    rw [trace]
    intro e hit a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 70 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 72 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 76 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 80 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 82 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 86 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 90 4 (by decide +kernel)
  obtain ⟨out, ran, agreement⟩ := path.scheduled env.schedule (firstEvents.length + rootEvents.length + callEvents.length + bitEvents.length) (BorrowAgreement.refl _ _)
    (fun event seen a member => within_scope (access event seen a member))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside; omega))
  have placed : ChunkCodePlacement riscvInstructions base reversed.mem :=
    ⟨env.parentPlacement.window, (canExec_cells_eq _ _ _ _ after).trans env.parentPlacement.executable,
      env.parentPlacement.packed⟩
  obtain ⟨actual, positive, agreed, stable⟩ := scheduled_wrapper_sail ran loaded placed c.wrapper_held env.ram access
    (env.board.of_system (((first.stable.trans root.stable).trans second.system).trans bit.system)) bit.alive
  exact ⟨_, actual, out, positive, agreed, stable, agreement, rfl, access⟩

end
end Crypto.Kzg.Interpolate.RISCV64
