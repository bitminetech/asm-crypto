import Proofs.KzgDomain.Qualified.RISCVRestoration

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Baseline (CallAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset read8_of_cell canExec_cells_eq allPerm_true_iff)
open Crypto.Kzg.Domain.Qualified.Borrowing (borrowedMemory borrowed_permissions borrowed_cells read_byte_of_cell)
open Crypto.Kzg.FrInverse.RISCV64 (epilogue saved restoreLoads allocation restored_frame_matches restored_frame_observations)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations execute)
open Crypto.HMACSHA256.RISCV64
  (ScopedPermissions within_scope frameSlot frameSlots aligned_link restoredFrame_pc restoredFrame_sp restoredFrame_slot restoredFrame_memory returned_other_register epilogueEvents)

private theorem restore_grants (slots : List (Reg × Nat)) (s : CPU)
    (safe : ∀ slot ∈ slots, slot.1 ≠ 2#5)
    (granted : ∀ slot ∈ slots,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * slot.2)) .double).permitted s.mem = true) :
    DataGrants (restoreLoads 0 slots ++
      [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation 0))) 2, scalar .ret 2]) s := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons slot tail ih =>
    let read := scalar (.load .double slot.1 2 (BitVec.ofNat 64 (0 + 8 * slot.2))) 2
    change ((read.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (restoreLoads 0 tail ++ [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation 0))) 2, scalar .ret 2])
        (read.step s)
    refine ⟨?_, ih _ (fun rest present => safe rest (List.mem_cons_of_mem _ present)) ?_⟩
    · change ((Access.read (s.reg 2#5 + BitVec.ofNat 64 (0 + 8 * slot.2)) .double).permitted s.mem && true) = true
      simpa only [Nat.zero_add, Bool.and_true] using granted slot List.mem_cons_self
    · intro next member
      have stack : (read.step s).reg 2#5 = s.reg 2#5 := by
        change ((s.advance 2).put slot.1 _).reg 2#5 = _
        rw [Crypto.RISCV64.reg_put, if_neg (Ne.symm (safe slot List.mem_cons_self))]
        rfl
      rw [stack]
      exact granted next (List.mem_cons_of_mem _ member)

section
variable {base : Addr} {s start mid entry reversed : CPU} {c : Invocation base s} {env : Environment base s}
  {firstEvents rootEvents callEvents bitEvents : List (List Access)} {m mRoot mCall mBit : Machine}
  (first : FirstCall c env firstEvents m start) (root : RootsRun c env firstEvents m start rootEvents mRoot mid)
  (second : SecondCall (mid := mid) c env (firstEvents.length + rootEvents.length) mRoot callEvents mCall entry)
  (bit : ReversalRun first root second bitEvents mBit reversed)

include first root second bit in
theorem ReversalRun.fixed (p : Addr) (inside : fixedRegion base s p) :
    reversed.mem.cells p = s.mem.cells p := by
  have held : (scope base s).protected p := .inl inside
  exact (bit.kept p held (fun hit => c.tableFixed p hit inside)).trans
    ((second.cell_eq root p held).trans (first.fixed_after_roots root p inside))

structure FinishRun (events : List (List Access)) (final : Machine) (out : CPU) : Prop where
  ran : SailWrapper env.schedule (firstEvents.length + rootEvents.length + callEvents.length + bitEvents.length)
    mBit reversed events final out
  alive : StateAgrees final out
  system : SystemRegistersAgree mBit final
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10#5 = 0
  fixedRegs : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = reversed.reg r
  cells : ∀ p, (scope base s).protected p → out.mem.cells p = reversed.mem.cells p
  accesses : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)
  tracePublic : events = epilogueEvents .key (base + 66#64) (s.reg 2#5 - 112#64)

include first root second bit in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4600000 in
theorem ReversalRun.run_finish :
    ∃ events final out, FinishRun (env := env) (firstEvents := firstEvents) (rootEvents := rootEvents)
      (callEvents := callEvents) (bitEvents := bitEvents) (mBit := mBit) (reversed := reversed) events final out := by
  let cpu := reversed
  have view : BorrowAgreement (scope base s).protected cpu reversed := BorrowAgreement.refl _ _
  have fixedCode (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      reversed.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    bit.fixed first root second _ (.inl (caller_region_contains_offset _ c.codeValid j fit))
  have viewCode (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      cpu.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    (view.memory _ (c.wrapper_held j fit)).trans (fixedCode j fit)
  have loaded {u : CPU} (code : ∀ j < byteLength riscvInstructions + 2,
      u.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j)) : Loaded (images base) u.mem := by
    constructor
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (code j (by omega)))).trans (c.parent_loaded.bytes () j fit)
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      change (((u.mem.perm (base + BitVec.ofNat 64 j)).w && !(u.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, code j (by omega)]
      exact c.parent_loaded.readOnly () j fit
  have exec : CodeGrants riscvInstructions base cpu :=
    ⟨c.wrapperAlign, (canExec_cells_eq _ _ _ _ (fun j fit => viewCode j (by omega))).trans c.wrapper_exec.executable⟩
  have reads (i : Fin 13) :
      (Access.read (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted cpu.mem = true := by
    have pos : cpu.reg 2#5 = (saves s).base := (bit.arguments first root second).2.trans (saves_base s).symm
    rw [pos]
    have readable (p : Addr) (hit : (saves s).Contains p) : cpu.mem.canRead p 1 = true :=
      (read_byte_of_cell (view.memory p (.inr (.inl (c.saves_inside p hit))))).trans (bit.save_readable first root second p hit)
    have granted := caller_region_read cpu.mem _ c.saves_valid readable (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
    have aligned : ((saves s).base + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
      rw [saves_base, BitVec.toNat_add, BitVec.toNat_sub_of_le (by
        change 112 ≤ (s.reg 2#5).toNat; have := c.enoughStack; omega), BitVec.toNat_ofNat]
      change ((s.reg 2#5).toNat - 112 + 8 * i.val % 2 ^ 64) % 2 ^ 64 % 8 = 0
      have := c.stackAlign
      omega
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and]
    exact granted
  have grants : DataGrants finishFragment cpu := by
    change DataGrants (epilogue 0) cpu
    exact restore_grants saved.zipIdx cpu (by decide +kernel)
      (fun pair member => reads ⟨pair.2, (show ∀ q ∈ saved.zipIdx, q.2 < 13 from (by decide +kernel)) pair member⟩)
  have pc : cpu.pc = (images base).address () + BitVec.ofNat 64 (riscvReversalCall + 4) := (bit.arguments first root second).1
  have path := fragment_replay (exact_fragments base).2.2 pc (loaded viewCode) exec grants
  have trace : observations finishFragment cpu = epilogueEvents .key (base + 66#64) (s.reg 2#5 - 112#64) := by
    change observations (epilogue 0) cpu = _
    rw [(restored_frame_observations cpu).1]
    change epilogueEvents .key reversed.pc (reversed.reg 2#5) = _
    rw [(bit.arguments first root second).1, (bit.arguments first root second).2]
  have access : ∀ e ∈ observations finishFragment cpu, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a) := by
    rw [trace]
    intro e member a seen
    unfold epilogueEvents at member
    rcases List.mem_append.mp member with saved | tail
    · exact c.wrapper_spill false Crypto.HMACSHA256.RISCV64.frameSlots 66 (by decide +kernel)
        (by decide +kernel) e saved a seen
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl <;> obtain rfl := List.mem_singleton.mp seen
      · rw [BitVec.add_assoc]
        exact c.wrapper_fetch 92 2 (by decide +kernel)
      · rw [BitVec.add_assoc]
        exact c.wrapper_fetch 94 2 (by decide +kernel)
  obtain ⟨out, ran, agrees⟩ := path.scheduled env.schedule
    (firstEvents.length + rootEvents.length + callEvents.length + bitEvents.length) view
    (fun e he a ha => within_scope (access e he a ha))
    (fun r j fit => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at fit; omega))
  have placement : ChunkCodePlacement riscvInstructions base reversed.mem :=
    ⟨env.parentPlacement.window, (canExec_cells_eq _ _ _ _ fixedCode).trans env.parentPlacement.executable,
      env.parentPlacement.packed⟩
  obtain ⟨final, positive, alive, stable⟩ := scheduled_wrapper_sail ran (loaded fixedCode) placement c.wrapper_held env.ram access
    (env.board.of_system (first.stable.trans (root.stable.trans (second.system.trans bit.system)))) bit.alive
  have serialEq := (finish_fragment_exec cpu).trans (restored_frame_matches cpu).1
  have sp := (bit.arguments first root second).2
  have readSaved (i : Fin 13) :
      cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    change reversed.mem.read64 (reversed.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [sp]
    exact bit.saved_word first root second i
  have register (r : Reg) : out.reg r = (execute finishFragment cpu).reg r := by
    unfold CPU.reg
    rw [agrees.registers]
  refine ⟨_, final, out, positive, alive, stable, ?_, ?_, ?_, ?_, ?_, ?_, access, ?_⟩
  · rw [← agrees.pc, serialEq, restoredFrame_pc]
    have target := readSaved ⟨0, by decide⟩
    change cpu.mem.read64 (cpu.reg 2#5 + 0#64) = s.reg 1#5 at target
    rw [show BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset .key) = 0#64 from rfl, target]
    exact aligned_link _ c.returnAlign
  · rw [register, serialEq, restoredFrame_sp]
    change reversed.reg 2#5 + 112#64 = _
    rw [sp, BitVec.sub_add_cancel]
  · intro i
    have inside : frameSlot i.val ∈ frameSlots := (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots from (by decide +kernel)) i
    have notSP : (frameSlot i.val).register ≠ 2#5 := (show ∀ j : Fin 13, (frameSlot j.val).register ≠ 2#5 from (by decide +kernel)) i
    rw [register, serialEq, restoredFrame_slot .key cpu _ inside notSP]
    change cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (0 + 8 * (frameSlot i.val).index)) = _
    rw [Crypto.HMACSHA256.RISCV64.frameSlot_index, Nat.zero_add]
    exact readSaved i
  · rw [register, serialEq, returned_other_register .key cpu 10#5 (by decide) (by decide +kernel)]
    exact bit.result.status
  · intro r member
    have notStack : r ≠ 2#5 := by
      rcases List.mem_cons.mp member with rfl | one
      · decide
      · obtain rfl := List.mem_singleton.mp one
        decide
    have notSaved : ∀ slot ∈ frameSlots, slot.register ≠ r := by
      rcases List.mem_cons.mp member with rfl | one
      · decide +kernel
      · obtain rfl := List.mem_singleton.mp one
        decide +kernel
    rw [register, serialEq, returned_other_register .key cpu r notStack notSaved]
  · intro p held
    have same := agrees.memory p held
    rw [serialEq, restoredFrame_memory] at same
    exact same.symm.trans (view.memory p held)
  · exact trace

end
end Crypto.Kzg.Domain.Qualified.RISCV64
