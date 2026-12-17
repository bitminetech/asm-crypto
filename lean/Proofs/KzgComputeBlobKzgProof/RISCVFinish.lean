import Proofs.KzgComputeBlobKzgProof.RISCVBranch

set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Baseline (CallAccess)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset read8_of_cell canExec_cells_eq allPerm_true_iff)
open Crypto.Kzg.FrInverse.RISCV64 (epilogue restoreLoads allocation restored_frame_matches restored_frame_observations)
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


open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

section
variable {size : Nat} {base : Addr} {s reversed : CPU} {env : Environment rom base s size} {start : Nat} {mBit : Machine}
structure FinishRun (off : Nat) (events : List (List Access)) (final : Machine) (out : CPU) : Prop where
  ran : SailWrapper env.schedule start
    mBit reversed events final out
  alive : StateAgrees final out
  system : SystemRegistersAgree mBit final
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10#5 = reversed.reg 10#5
  fixedRegs : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = reversed.reg r
  cells : ∀ p, (scope rom base s size).protected p → out.mem.cells p = reversed.mem.cells p
  accesses : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope rom base s size) (memoryEvent a)
  tracePublic : events = epilogueEvents .key (base + BitVec.ofNat 64 off) (s.reg 2#5 - 112#64)


set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_slot)

theorem local_frame_base (s : CPU) : (localFrame s).base = s.reg 2#5 - 112#64 := rfl

theorem tiny_finish_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 184 finishFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 184 finishFragment = true
  decide +kernel

theorem invalid_finish_checked (base : Addr) :
    Crypto.RISCV64.Linked.checkFragment (images base) () 216 finishFragment = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) () 216 finishFragment = true
  decide +kernel

theorem Intact.finish (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (h : Intact c reversed) (r : Resume s s reversed)
    {off : Nat} (valid : off = 152 ∨ off = 184 ∨ off = 216) (atExit : reversed.pc = base + BitVec.ofNat 64 off)
    (state : StateAgrees mBit reversed) (board : ScalarBoard mBit) :
    ∃ events final out, FinishRun (env := env) (start := tick)
      (mBit := mBit) (reversed := reversed) off events final out := by
  have stack : reversed.reg 2#5 = s.reg 2#5 - 112#64 := r.stack
  have cells := h.saved
  have priorWord (i : Fin 13) :
      (framed 0 s).mem.read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    rw [(entered_frame_matches s).1]
    have word := enteredFrame_slot .key s i
    simp only [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
      Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, Nat.zero_add] at word
    exact word
  have savedWord (i : Fin 13) :
      reversed.mem.read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    refine Eq.trans ?_ (priorWord i)
    rw [← local_frame_base]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (caller_region_contains_offset _ c.local_valid _ (by
      change 8 * i.val + j.val < 112;have := i.isLt;have := j.isLt;omega))
  let cpu := reversed
  obtain ⟨loaded,exec⟩ := c.reload (u := reversed) h.code
  have reads (i : Fin 13) :
      (Access.read (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted cpu.mem = true := by
    have pos : cpu.reg 2#5 = (localFrame s).base := stack.trans (local_frame_base s).symm
    rw [pos]
    have readable (p : Addr) (hit : (localFrame s).Contains p) : cpu.mem.canRead p 1 = true :=
      Crypto.Kzg.ComputeCells.RISCV64.Readable.same (h.saved p hit) (by
        rw [(entered_frame_matches s).1,Crypto.HMACSHA256.RISCV64.enteredFrame_memory]
        exact Crypto.HMACSHA256.ARM64.writeWords_canRead s.mem _ _ 13 p 1
          (c.readable p (.inr (.inl (c.local_inside p hit)))))
    have granted := caller_region_read cpu.mem _ c.local_valid readable (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
    have aligned : ((localFrame s).base + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
      rw [local_frame_base, BitVec.toNat_add, BitVec.toNat_sub_of_le (by
        change 112 ≤ (s.reg 2#5).toNat; have := c.enough; omega), BitVec.toNat_ofNat]
      change ((s.reg 2#5).toNat - 112 + 8 * i.val % 2 ^ 64) % 2 ^ 64 % 8 = 0
      have := c.stackAlign
      omega
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and]
    exact granted
  have grants : DataGrants finishFragment cpu := by
    change DataGrants (epilogue 0) cpu
    exact restore_grants Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx cpu (by decide +kernel)
      (fun pair member => reads ⟨pair.2, (show ∀ q ∈ Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx, q.2 < 13 from (by decide +kernel)) pair member⟩)
  have pc : cpu.pc = (images base).address () + BitVec.ofNat 64 off := atExit
  have check : Crypto.RISCV64.Linked.checkFragment (images base) () off finishFragment = true := by
    rcases valid with rfl|rfl|rfl
    · exact finish_checked base
    · exact tiny_finish_checked base
    · exact invalid_finish_checked base
  have path := fragment_replay check pc loaded exec grants
  have trace : observations finishFragment cpu = epilogueEvents .key (base + BitVec.ofNat 64 off) (s.reg 2#5 - 112#64) := by
    change observations (epilogue 0) cpu = _
    rw [(restored_frame_observations cpu).1]
    change epilogueEvents .key reversed.pc (reversed.reg 2#5) = _
    rw [atExit, stack]
  have access : ∀ e ∈ observations finishFragment cpu, ∀ a ∈ e, CallAccess (scope rom base s size) (memoryEvent a) := by
    rw [trace]
    intro e member a seen
    unfold epilogueEvents at member
    rcases List.mem_append.mp member with saved | tail
    · exact c.wrapper_spill false Crypto.HMACSHA256.RISCV64.frameSlots off (by rcases valid with rfl|rfl|rfl <;> decide +kernel)
        (by decide +kernel) e saved a seen
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl <;> obtain rfl := List.mem_singleton.mp seen
      · rw [BitVec.add_assoc]
        rw [← BitVec.ofNat_add (n := 64) off 26]
        exact c.wrapper_fetch (off+26) 2 (by rcases valid with rfl|rfl|rfl <;> decide +kernel)
      · rw [BitVec.add_assoc]
        rw [← BitVec.ofNat_add (n := 64) off 28]
        exact c.wrapper_fetch (off+28) 2 (by rcases valid with rfl|rfl|rfl <;> decide +kernel)
  obtain ⟨final,out,step,agrees,_⟩ := move c env tick board state h.code path access
  have serialEq := (finish_fragment_exec cpu).trans (restored_frame_matches cpu).1
  have sp := stack
  have readSaved (i : Fin 13) :
      cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    change reversed.mem.read64 (reversed.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [sp]
    exact savedWord i
  have register (r : Reg) : out.reg r = (execute finishFragment cpu).reg r := by
    unfold CPU.reg
    rw [agrees.registers]
  refine ⟨_, final, out, step.path, step.state, step.system, ?_, ?_, ?_, ?_, ?_, ?_, access, ?_⟩
  · rw [← agrees.pc, serialEq, restoredFrame_pc]
    have target := readSaved ⟨0, by decide⟩
    change cpu.mem.read64 (cpu.reg 2#5 + 0#64) = s.reg 1#5 at target
    rw [show BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset .key) = 0#64 from rfl, target]
    exact aligned_link _ c.link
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
    exact same.symm
  · exact trace

#print axioms Intact.finish
end
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
