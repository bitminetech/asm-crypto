import Proofs.SHA512Block.RISCV64SeedPadPublicTrace
import Proofs.Ed25519PublicKey.RISCV64BorrowedSHA

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute publicPath public_path PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def lengthLoopRegisters : List Reg := [0, 2, 7, 8, 9, 18, 28]
private def writeKnown := (publicPath lengthWriteCore lengthLoopRegisters).getD []

set_option maxRecDepth 8192 in
private theorem lengthStoreTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : LengthStorePlacement s) (pt : LengthStorePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow lengthLoopRegisters s t) :
    ∃ es, BorrowedSailTrace a.protected s es (lengthRun lengthStore s) ∧
      BorrowedSailTrace b.protected t es (lengthRun lengthStore t) ∧
      PublicFlow lengthLoopRegisters (lengthRun lengthStore s) (lengthRun lengthStore t) ∧ es.length ≤ 64 := by
  have flow : publicPath lengthWriteCore lengthLoopRegisters = some writeKnown := by decide +kernel
  obtain ⟨_, storeS, storeT, written, c0⟩ := borrowedSegment_matchedPublic_count ps.wrote pt.wrote rs rt
    (by decide +kernel) (by decide +kernel) lengthWriteBody_decode flow same
  have branchS := BorrowedSailTrace.fromSeed (lengthBranch_borrowedObserved (lengthBranchReady s) ps.fetch ps.loaded
    (rs.preserved storeS.permissions))
  have branchT := BorrowedSailTrace.fromSeed (lengthBranch_borrowedObserved (lengthBranchReady t) pt.fetch pt.loaded
    (rt.preserved storeT.permissions))
  have equal : [[Access.fetch (lengthBranchReady s).pc 4]] = [[Access.fetch (lengthBranchReady t).pc 4]] :=
    congrArg (fun pc => [[Access.fetch pc 4]]) written.pc
  have endS := storeS.append branchS
  have endT := storeT.append (equal.symm ▸ branchT)
  rw [← lengthStore_shape] at endS endT
  have vs := lengthStore_effect s
  have vt := lengthStore_effect t
  have index := same.regs 7#5 (by decide)
  have pc : (lengthRun lengthStore s).pc = (lengthRun lengthStore t).pc := by
    rw [vs.pc, vt.pc, same.pc, index]
  refine ⟨_, endS, endT, ⟨pc, ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c0, List.length_singleton]
    decide +kernel
  intro r hr
  simp only [lengthLoopRegisters, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact vs.stack.trans ((same.regs 2#5 (by decide)).trans vt.stack.symm)
  · exact vs.index.trans ((congrArg (· - 1#64) index).trans vt.index.symm)
  · exact vs.context.trans ((same.regs 8#5 (by decide)).trans vt.context.symm)
  · exact vs.output.trans ((same.regs 9#5 (by decide)).trans vt.output.symm)
  · exact vs.buffer.trans ((same.regs 18#5 (by decide)).trans vt.buffer.symm)
  · exact vs.pointer.trans ((congrArg (· + 1#64) (same.regs 28#5 (by decide))).trans vt.pointer.symm)

set_option maxRecDepth 8192 in
theorem seedLengthStores_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : ∀ i : Fin 8, LengthStorePlacement (runLengthStores s i.val))
    (pt : ∀ i : Fin 8, LengthStorePlacement (runLengthStores t i.val))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 7, 8, 9, 18, 28] s t) (n : Nat) (bound : n ≤ 8) :
    ∃ es, BorrowedSailTrace a.protected s es (runLengthStores s n) ∧
      BorrowedSailTrace b.protected t es (runLengthStores t n) ∧
      PublicFlow [0, 2, 7, 8, 9, 18, 28] (runLengthStores s n) (runLengthStores t n) ∧ es.length ≤ n * 64 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prevS, prevT, ready, prev⟩ := ih (by omega)
    obtain ⟨_, nextS, nextT, advanced, step⟩ := lengthStoreTrace_count (ps ⟨n, by omega⟩) (pt ⟨n, by omega⟩)
      (rs.preserved prevS.permissions) (rt.preserved prevT.permissions) ready
    refine ⟨_, prevS.append nextS, prevT.append nextT, advanced, ?_⟩
    simp only [List.length_append]
    omega

set_option maxRecDepth 8192 in
theorem seedLengthStores_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : ∀ i : Fin 8, LengthStorePlacement (runLengthStores s i.val))
    (pt : ∀ i : Fin 8, LengthStorePlacement (runLengthStores t i.val))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 7, 8, 9, 18, 28] s t) (n : Nat) (bound : n ≤ 8) :
    ∃ es, BorrowedSailTrace a.protected s es (runLengthStores s n) ∧
      BorrowedSailTrace b.protected t es (runLengthStores t n) ∧
      PublicFlow [0, 2, 7, 8, 9, 18, 28] (runLengthStores s n) (runLengthStores t n) := by
  obtain ⟨es, a, b, f, _⟩ := seedLengthStores_sailTracePublic_count ps pt rs rt same n bound
  exact ⟨es, a, b, f⟩

private def reverseInputs : List Reg := [0, 7, 28]
private def swaps := lengthSwapBytes 0#64 ++ lengthSwapBytes 8#64 ++ lengthReverseLatch
private def swapInputs : List Reg := [0, 7, 28, 29, 30]
private def swapOutputs := (publicPath swaps swapInputs).getD []

private theorem reverseAddresses_observed {s t : CPU} (pc : s.pc = t.pc) :
    observePolyCode lengthReverseAddresses s = observePolyCode lengthReverseAddresses t := by
  change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 2], [.fetch (s.pc + 4#64 + 2#64) 4],
    [.fetch (s.pc + 4#64 + 2#64 + 4#64) 2]] =
    [[Access.fetch t.pc 4], [.fetch (t.pc + 4#64) 2], [.fetch (t.pc + 4#64 + 2#64) 4],
    [.fetch (t.pc + 4#64 + 2#64 + 4#64) 2]]
  rw [pc]

set_option maxRecDepth 8192 in
private theorem reverseCycleTrace_count {s t : CPU} {a b : BorrowScope}
    (ps : Part lengthReverseCycleImage lengthReverseCycle s) (pt : Part lengthReverseCycleImage lengthReverseCycle t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow reverseInputs s t) :
    ∃ es, BorrowedSailTrace a.protected s es (execute lengthReverseCycle s) ∧
      BorrowedSailTrace b.protected t es (execute lengthReverseCycle t) ∧
      PublicFlow reverseInputs (execute lengthReverseCycle s) (execute lengthReverseCycle t) ∧ es.length ≤ 64 := by
  have shape : lengthReverseCycle = lengthReverseAddresses ++ swaps := by
    unfold lengthReverseCycle swaps
    simp only [List.append_assoc]
  have addrS := addresses_effect s
  have addrT := addresses_effect t
  have index := same.regs 7#5 (by decide)
  have base := same.regs 28#5 (by decide)
  have ready : PublicFlow swapInputs (execute lengthReverseAddresses s) (execute lengthReverseAddresses t) := by
    refine ⟨addrS.2.2.2.1.trans ((congrArg (· + 12#64) same.pc).trans addrT.2.2.2.1.symm), ?_⟩
    intro r h
    simp only [swapInputs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact addrS.2.2.2.2.1.trans (index.trans addrT.2.2.2.2.1.symm)
    · exact addrS.2.2.2.2.2.trans (base.trans addrT.2.2.2.2.2.symm)
    · exact addrS.1.trans ((congrArg₂ (· + ·) base index).trans addrT.1.symm)
    · exact addrS.2.1.trans ((congrArg₂ (fun x y => 7#64 - x + y) index base).trans addrT.2.1.symm)
  have check : publicPath swaps swapInputs = some swapOutputs := by decide +kernel
  obtain ⟨obs, after⟩ := public_path check ready
  have pre := reverseAddresses_observed same.pc
  have post := (observePoly_eq swaps (execute lengthReverseAddresses s)).trans
    (obs.trans (observePoly_eq swaps (execute lengthReverseAddresses t)).symm)
  have matching : observePolyCode lengthReverseCycle s = observePolyCode lengthReverseCycle t := by
    rw [shape, observeAppend, observeAppend, pre, post]
  have ranS := borrowedSegment_observed ps (by decide +kernel) (by decide +kernel) lengthReverseCycle_decode rs
  have ranT := borrowedSegment_observed pt (by decide +kernel) (by decide +kernel) lengthReverseCycle_decode rt
  have finish : PublicFlow swapOutputs (execute lengthReverseCycle s) (execute lengthReverseCycle t) := by
    rw [shape, Crypto.Poly1305.RISCV64.execute_append, Crypto.Poly1305.RISCV64.execute_append]
    exact after
  have subset : ∀ r : Reg, r ∈ reverseInputs → r ∈ swapOutputs := by decide +kernel
  refine ⟨_, ranS, matching.symm ▸ ranT, ⟨finish.pc, fun r h => finish.regs r (subset r h)⟩, ?_⟩
  rw [observePolyCode_length]
  decide +kernel

set_option maxRecDepth 8192 in
theorem seedLengthReverse_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse s i.val))
    (pt : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse t i.val))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 7, 28] s t) (n : Nat) (bound : n ≤ 4) :
    ∃ es, BorrowedSailTrace a.protected s es (runLengthReverse s n) ∧
      BorrowedSailTrace b.protected t es (runLengthReverse t n) ∧
      PublicFlow [0, 7, 28] (runLengthReverse s n) (runLengthReverse t n) ∧ es.length ≤ n * 64 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prevS, prevT, ready, prev⟩ := ih (by omega)
    obtain ⟨_, nextS, nextT, advanced, step⟩ := reverseCycleTrace_count (ps ⟨n, by omega⟩) (pt ⟨n, by omega⟩)
      (rs.preserved prevS.permissions) (rt.preserved prevT.permissions) ready
    refine ⟨_, prevS.append nextS, prevT.append nextT, advanced, ?_⟩
    simp only [List.length_append]
    omega

set_option maxRecDepth 8192 in
theorem seedLengthReverse_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse s i.val))
    (pt : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse t i.val))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 7, 28] s t) (n : Nat) (bound : n ≤ 4) :
    ∃ es, BorrowedSailTrace a.protected s es (runLengthReverse s n) ∧
      BorrowedSailTrace b.protected t es (runLengthReverse t n) ∧
      PublicFlow [0, 7, 28] (runLengthReverse s n) (runLengthReverse t n) := by
  obtain ⟨es, a, b, f, _⟩ := seedLengthReverse_sailTracePublic_count ps pt rs rt same n bound
  exact ⟨es, a, b, f⟩

end Crypto.SHA512Block.RISCV64
