import Proofs.KzgBitReversal.ARM64ScalarTrace
import Proofs.KzgBitReversal.ARM64ABI

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)

private theorem unchanged_store (m : Arm64.Memory) (dst p value : Word)
    (outside : ∀ j < 8, p ≠ dst + BitVec.ofNat 64 j) :
    (m.write64 dst value).cells p = m.cells p := by
  apply write64_cells_outside
  by_contra near
  exact outside (p - dst).toNat (by omega) (by rw [address_reconstruct])

private theorem preserve_pair_store (s : Arm64.State) (src1 src2 : Arm64.Reg) (mode : Arm64.AddrMode)
    (p : Word) (safe : ∀ a ∈ dataAccesses (.stp .W64 src1 src2 mode) s,
      a.write = true → ∀ j < a.bytes, p ≠ a.address + BitVec.ofNat 64 j) :
    (execute (.stp .W64 src1 src2 mode) s).mem.cells p = s.mem.cells p := by
  let dst := (Arm64.evalAddrMode s mode).1
  have left : ∀ j < 8, p ≠ dst + BitVec.ofNat 64 j := by
    intro j inside
    exact safe ⟨true, dst, 8⟩ (by simp [dataAccesses, dst, Arm64.MemWidth.bytes]) rfl j inside
  have right : ∀ j < 8, p ≠ dst + 8#64 + BitVec.ofNat 64 j := by
    intro j inside
    exact safe ⟨true, dst + 8#64, 8⟩ (by simp [dataAccesses, dst, Arm64.MemWidth.bytes]) rfl j inside
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
  repeat' split
  all_goals first
    | rfl
    | simp only [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.writeReg64,
        Arm64.State.setMem, Arm64.Memory.writeSized]
      rw [unchanged_store _ _ _ _ right, unchanged_store _ _ _ _ left]

private theorem scalar_memory (i : Arm64.Instr) (s : Arm64.State) (site : i ∈ scalarSites) :
    (execute i s).mem = s.mem := by
  simp only [scalarSites, setup, indexPair, addresses, advance, List.append_assoc, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    simp [zeroSize, execute, Arm64.execInstWithSvc, Arm64.execDataProc1,
      Arm64.execDataProc2, Arm64.execDataProc3, Arm64.execAddSubImm, Arm64.execAddSubShift,
      Arm64.execMoveWide, Arm64.execLogicalShift, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setPState, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.lr]
    try (split <;> rfl)

private theorem exchange_frame (i : Arm64.Instr) (s : Arm64.State) (site : i ∈ exchange) (p : Word)
    (safe : ∀ a ∈ dataAccesses i s, a.write = true →
      ∀ j < a.bytes, p ≠ a.address + BitVec.ofNat 64 j) :
    (execute i s).mem.cells p = s.mem.cells p := by
  simp only [exchange, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp]
    repeat' split
    all_goals rfl
  · simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp]
    repeat' split
    all_goals rfl
  · exact preserve_pair_store _ _ _ _ _ safe
  · exact preserve_pair_store _ _ _ _ _ safe
  · simp [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.Reg.x14]
  · simp [execute, Arm64.execInstWithSvc]
    split <;> rfl

private theorem pair_code_sites (n : Nat) :
    ∀ i ∈ exchangeCode n, i ∈ exchange := by
  induction n with
  | zero => simp [exchangeCode]
  | succ n ih =>
    intro i seen
    rcases List.mem_append.mp seen with first | later
    · exact first
    · exact ih i later

private theorem visit_sites {bits stride : Nat} (index : Index bits) :
    ∀ i ∈ visitCode stride index, i ∈ scalarSites ∨ i ∈ exchange := by
  intro i seen
  rcases List.mem_append.mp seen with invert | later
  · exact Or.inl (by simp [scalarSites, invert])
  · by_cases swaps : index.val < (reversed bits index).val
    · simp only [if_pos swaps] at later
      rcases List.mem_append.mp later with locate | bytes
      · exact Or.inl (by simp [scalarSites, locate])
      · exact Or.inr (pair_code_sites _ _ bytes)
    · simp [swaps] at later

private theorem scan_sites (bits stride n start : Nat) :
    ∀ i ∈ scanCode bits stride n start, i ∈ scalarSites ∨ i ∈ exchange := by
  induction n generalizing start with
  | zero => simp [scanCode]
  | succ n ih =>
    intro i seen
    simp only [scanCode] at seen
    split at seen
    · rcases List.mem_append.mp seen with here | rest
      · rcases List.mem_append.mp here with visit | advance
        · exact visit_sites _ i visit
        · exact Or.inl (by simp [scalarSites, advance])
      · exact ih _ _ rest
    · simp at seen

theorem invocation_sites (bits stride : Nat) :
    ∀ i ∈ invocationCode bits stride, i ∈ scalarSites ∨ i ∈ exchange := by
  intro i seen
  rcases List.mem_append.mp seen with head | last
  · rcases List.mem_append.mp head with guard | body
    · exact Or.inl (by obtain rfl := List.mem_singleton.mp guard; simp [scalarSites])
    · by_cases empty : stride = 0
      · simp [empty] at body
      · simp only [if_neg empty] at body
        rcases List.mem_append.mp body with setup | scan
        · exact Or.inl (by simp [scalarSites, setup])
        · exact scan_sites bits stride _ _ i scan
  · exact Or.inl (by obtain rfl := List.mem_singleton.mp last; simp [scalarSites])

theorem replay_outside {program : Arm64.Program} {s t : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay program s code events t)
    (sites : ∀ i ∈ code, i ∈ scalarSites ∨ i ∈ exchange)
    (p : Word) (safe : ∀ event ∈ events, ¬(observedAccessEvent event).writes p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step before after i tail observations active declared fetched rest ih =>
    have step : (execute i before).mem.cells p = before.mem.cells p := by
      rcases sites i List.mem_cons_self with scalar | swap
      · exact congrArg (·.cells p) (scalar_memory i before scalar)
      · apply exchange_frame i before swap p
        intro a present writes j within eq
        exact safe _ List.mem_cons_self ⟨a, present, writes, j, within, eq⟩
    exact (ih (fun i seen => sites i (List.mem_cons_of_mem _ seen))
      (fun event seen => safe event (List.mem_cons_of_mem _ seen))).trans step

end Crypto.KzgBitReversal.ARM64
