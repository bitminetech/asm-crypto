import Proofs.KzgEvalToCoeff.RISCVRun

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.RISCV64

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

def reversalEntry (base : Addr) (s : CPU) := reversalCall.step (reversalReady base s)

theorem root_entry_keeps_output (base : Addr) (s : CPU) : (rootEntry base s).reg 9#5 = s.reg 10#5 := by
  rw [rootEntry, rootsCall, near_call_reg, reg_put, if_neg (by decide : (9#5 : Reg) ≠ 1#5)]
  change ((((((framed 0 s).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put
    10#5 (s.reg 11#5)).put 11#5 (s.reg 11#5)).put 10#5
    (inputAddress base riscvRootsOrderDelta)).reg 9#5 = _
  simp (config := {decide := true}) [reg_put]

theorem RootsRun.middle_arguments {base : Addr} {s start mid : CPU} {c : Invocation base s}
    {env : Environment base s} {before : List (List Access)} {m actual : Machine} {rootObs : List (List Access)}
    (root : RootsRun c env before m start rootObs actual mid) :
    mid.pc = base + 48#64 ∧ mid.reg 2#5 = s.reg 2#5 - 112#64 ∧ mid.reg 9#5 = s.reg 10#5 := by
  exact ⟨root.result.pc.trans c.root_edge.2, root.result.stack.trans (root_entry_stack base s),
    (root.result.saved ⟨2, by decide⟩).trans (root_entry_keeps_output base s)⟩

private theorem reversal_ready_regs (base : Addr) (s : CPU) :
    (reversalReady base s).reg 2#5 = s.reg 2#5 ∧ (reversalReady base s).reg 10#5 = s.reg 9#5 ∧
      (reversalReady base s).reg 11#5 = inputAddress base riscvReversalOrderDelta ∧ (reversalReady base s).reg 12#5 = inputAddress base riscvReversalStrideDelta := by
  let q := ((s.put 10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvReversalOrderDelta)).put 12#5 (inputAddress base riscvReversalStrideDelta)
  change q.reg 2#5 = s.reg 2#5 ∧ q.reg 10#5 = s.reg 9#5 ∧ q.reg 11#5 = inputAddress base riscvReversalOrderDelta ∧ q.reg 12#5 = inputAddress base riscvReversalStrideDelta
  simp (config := {decide := true}) only [q, reg_put, if_pos, if_neg, if_true, if_false]

theorem reversal_entry_arguments (base : Addr) (s : CPU) :
    (reversalEntry base s).reg 2#5 = s.reg 2#5 ∧ (reversalEntry base s).reg 10#5 = s.reg 9#5 ∧
      (reversalEntry base s).reg 11#5 = inputAddress base riscvReversalOrderDelta ∧ (reversalEntry base s).reg 12#5 = inputAddress base riscvReversalStrideDelta := by
  have keeps (r : Reg) (other : r ≠ 1#5) :
      (reversalEntry base s).reg r = (reversalReady base s).reg r := by
    rw [reversalEntry, reversalCall, near_call_reg, reg_put, if_neg other]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero _).symm
    · rfl
  have regs := reversal_ready_regs base s
  exact ⟨(keeps _ (by decide)).trans regs.1, (keeps _ (by decide)).trans regs.2.1,
    (keeps _ (by decide)).trans regs.2.2.1, (keeps _ (by decide)).trans regs.2.2.2⟩

theorem reversal_entry_edge {base : Addr} {s : CPU} (pc : s.pc = base + 48#64) :
    (reversalEntry base s).pc = reversalBase base ∧ (reversalEntry base s).reg 1#5 = base + 70#64 ∧
      (reversalEntry base s).mem = s.mem := by
  have site : (reversalReady base s).pc = base + BitVec.ofNat 64 riscvReversalCall := by
    change s.pc + 18#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  exact reversal_edge site

theorem FirstCall.fixed_after_roots {base : Addr} {s start mid : CPU} {c : Invocation base s}
    {env : Environment base s} {before roots : List (List Access)} {m actual : Machine}
    (first : FirstCall c env before m start) (root : RootsRun c env before m start roots actual mid)
    (p : Addr) (fixed : fixedRegion base s p) : mid.mem.cells p = s.mem.cells p := by
  have original : (rootEntry base s).mem.cells p = s.mem.cells p := by
    rw [show rootEntry base s = Crypto.X25519.Invert.RISCV64.execute rootFragment s from (roots_fragment_exec base s c.pc).symm]
    exact c.first_frame p (fun exclusive => exclusive.elim (fun stack => c.stackFixed p stack fixed)
      (fun dest => dest.elim (fun h => c.tableFixed p h fixed) (fun h => c.polyFixed p h fixed)))
  exact (root.kept p (.inl fixed) (fun hit => by
    rcases c.root_use p hit with stack | table | data
    · exact c.stackFixed p stack fixed
    · exact c.tableFixed p table fixed
    · exact c.polyFixed p data fixed)).trans ((first.agreement.memory p (.inl fixed)).symm.trans original)

theorem FirstCall.poly_cells {base : Addr} {s start mid : CPU} {c : Invocation base s}
    {env : Environment base s} {before roots : List (List Access)} {m actual : Machine}
    (first : FirstCall c env before m start) (root : RootsRun c env before m start roots actual mid)
    (p : Addr) (hit : (poly s).Contains p) : mid.mem.cells p = s.mem.cells p := by
  have held : (scope base s).protected p := .inr (.inr (.inr hit))
  have original : (rootEntry base s).mem.cells p = s.mem.cells p := by
    rw [rootEntry,(roots_edge (base := base) (s := rootsReady base s) (by rw [ready_pc,c.pc];rfl)).2.2]
    change (framed 0 s).mem.cells p = _
    rw [(entered_frame_matches s).1]
    apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
    have fit : 480 + 112 ≤ (frame s).bytes := by change 592 ≤ 592; decide
    have away := Crypto.ARM64.Imported.caller_outside_delta (saves s)
      (Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid fit) p
      (fun atSave => c.stackPoly p ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ c.frame_valid fit _ atSave,hit⟩)
    rw [saves_base] at away
    change 112 ≤ (p - (s.reg 2#5 - 112#64)).toNat at away
    change 104 ≤ (p - (s.reg 2#5 - 112#64 + 0#64)).toNat
    rw [BitVec.add_zero]
    omega
  refine (root.kept p held ?_).trans ((first.agreement.memory p held).symm.trans original)
  rintro (stack|dest)
  · exact c.stackPoly p ⟨c.root_inside p stack,hit⟩
  · exact c.tablePoly p ⟨root_table base s ▸ dest,hit⟩

theorem FirstCall.second_replay {base : Addr} {s start mid : CPU} {c : Invocation base s}
    {env : Environment base s} {before roots : List (List Access)} {m actual : Machine}
    (first : FirstCall c env before m start) (root : RootsRun c env before m start roots actual mid) :
    Replay (images base) mid (observations reversalFragment mid) (reversalEntry base mid) := by
  have code : Loaded (images base) mid.mem := by
    constructor
    · rintro ⟨⟩ j fits
      change UInt8.ofBitVec (mid.mem.read8 (base + BitVec.ofNat 64 j)) = _
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) := .inl
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (first.fixed_after_roots root _ fixedHeld))).trans
        (c.parent_loaded.bytes () j fits)
    · rintro ⟨⟩ j fits
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) := .inl
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      have eq := first.fixed_after_roots root _ fixedHeld
      change (((mid.mem.perm (base + BitVec.ofNat 64 j)).w && !(mid.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, eq]
      exact c.parent_loaded.readOnly () j fits
  have executable : CodeGrants riscvInstructions base mid := by
    refine ⟨c.wrapperAlign, ?_⟩
    apply (canExec_cells_eq _ _ _ _ (fun j fits => first.fixed_after_roots root _ (.inl
      (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions + 2; omega))))).trans
    exact c.wrapper_exec.executable
  have pc : mid.pc = base + BitVec.ofNat 64 (riscvRootsCall + 4) := root.middle_arguments.1
  have rights : DataGrants reversalFragment mid := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  rw [reversalEntry, ← reversal_fragment_exec base mid root.middle_arguments.1]
  exact fragment_replay (r := ()) (exact_fragments base).2.1 pc code executable rights

end Crypto.Kzg.EvalToCoeff.RISCV64
