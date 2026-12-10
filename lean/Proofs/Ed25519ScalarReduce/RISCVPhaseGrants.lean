import Proofs.Ed25519ScalarReduce.RISCVReturn
import Proofs.Ed25519ScalarReduce.RISCVInterleaving
import Proofs.AES128CTR.RISCV64CallerData

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 10000
set_option maxHeartbeats 3900000

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Poly1305.RISCV64 (DataGrants execute_grants)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm frameSlots)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

private structure AccessPreserved (source live : Memory) : Prop where
  read : ∀ p n, source.canRead p n = true → live.canRead p n = true
  write : ∀ p n, source.canWrite p n = true → live.canWrite p n = true

private theorem AccessPreserved.trans {m n k : Memory} (a : AccessPreserved m n) (b : AccessPreserved n k) :
    AccessPreserved m k :=
  ⟨fun p len ok => b.read p len (a.read p len ok), fun p len ok => b.write p len (a.write p len ok)⟩

private theorem poly_access (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    AccessPreserved s.mem (Crypto.Poly1305.RISCV64.execute ops s).mem :=
  ⟨fun p n => (execute_grants ops s p n).2, fun p n ok => (execute_grants ops s p n).1.trans ok⟩

private theorem extended_access (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    AccessPreserved s.mem (Crypto.P256.ModAdd.RISCV64.execute ops s).mem := by
  induction ops generalizing s with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | cons op tail ih =>
    have head : AccessPreserved s.mem (op.step s).mem := by
      refine ⟨op.keeps_read s, ?_⟩
      intro p n valid
      rw [Arm64.Memory.canWrite, allPerm_eq_of_perm (op.permissions s)]
      exact valid
    exact head.trans (ih _)

private theorem Invocation.sum_access {base : Addr} (call : Invocation base) :
    AccessPreserved call.cpu.mem (sumEntry call.cpu).mem := by
  rw [call.sum_inputs.memory]
  exact (show AccessPreserved call.cpu.mem (upperEntry call.cpu).mem from
    ⟨call.upper_can_read, call.upper_can_write⟩).trans
    (poly_access ScalarMul.RISCV64.program (upperEntry call.cpu))

private theorem Invocation.literal_access {base : Addr} (call : Invocation base) :
    AccessPreserved call.cpu.mem (afterSum call.cpu).mem := by
  exact call.sum_access.trans (extended_access Crypto.Ed25519.ScalarAdd.RISCV64.code (sumEntry call.cpu))

private theorem Invocation.final_access {base : Addr} (call : Invocation base) :
    AccessPreserved call.cpu.mem (finalEntry call.cpu).mem := by
  rw [call.final_inputs.memory, one_memory_words]
  refine call.literal_access.trans ⟨?_, ?_⟩
  · intro p n ok
    exact writeWords_canRead _ _ _ _ _ _ ok
  · intro p n ok
    rw [writeWords_canWrite]
    exact ok

private theorem Invocation.stack_read_grant {base : Addr} (call : Invocation base) {live : Memory}
    (access : AccessPreserved call.cpu.mem live) (start size : Nat) (valid : start + size ≤ 272)
    (aligned : start % 8 = 0) (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ size) :
    (Access.read ((regionSlice (stackRegion call.cpu) start size).base + BitVec.ofNat 64 off) .double).permitted live = true :=
  read_grant live _ (regionSlice_valid _ _ _ call.stack.valid valid)
    (aligned_add _ start call.stack_base_alignment aligned)
    (fun p h => access.read p 1 (call.stack.read p (regionSlice_inside _ _ _ call.stack.valid valid p h))) off even fits

private theorem Invocation.stack_write_grant {base : Addr} (call : Invocation base) {live : Memory}
    (access : AccessPreserved call.cpu.mem live) (start size : Nat) (valid : start + size ≤ 272)
    (aligned : start % 8 = 0) (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ size) :
    (Access.write ((regionSlice (stackRegion call.cpu) start size).base + BitVec.ofNat 64 off) .double).permitted live = true :=
  write_grant live _ (regionSlice_valid _ _ _ call.stack.valid valid)
    (aligned_add _ start call.stack_base_alignment aligned)
    (fun p h => access.write p 1 (call.stackWrite p (regionSlice_inside _ _ _ call.stack.valid valid p h))) off even fits

theorem Invocation.sum_grants {base : Addr} (call : Invocation base) :
    Crypto.AES128CTR.RISCV64.DataGrants Crypto.Ed25519.ScalarAdd.RISCV64.code (sumEntry call.cpu) := by
  apply Crypto.Ed25519.ScalarAdd.RISCV64.call_grants
  have args := call.sum_inputs
  have localBase : (localRegion call.cpu).base = (stackRegion call.cpu).base + 32#64 := rfl
  have a : (sumEntry call.cpu).reg 10#5 = (regionSlice (stackRegion call.cpu) 96 32).base := by
    have h : (sumEntry call.cpu).reg 10#5 = _ := args.left
    rw [h, localBase]
    change (stackRegion call.cpu).base + 32#64 + 64#64 = (stackRegion call.cpu).base + 96#64
    bv_omega
  have b : (sumEntry call.cpu).reg 11#5 = (regionSlice (stackRegion call.cpu) 128 32).base := by
    have h : (sumEntry call.cpu).reg 11#5 = _ := args.right
    rw [h, localBase]
    change (stackRegion call.cpu).base + 32#64 + 96#64 = (stackRegion call.cpu).base + 128#64
    bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro off even fits
  · rw [a]
    exact call.stack_read_grant call.sum_access 96 32 (by decide) (by decide) off even fits
  · rw [b]
    exact call.stack_read_grant call.sum_access 128 32 (by decide) (by decide) off even fits
  · have h : (sumEntry call.cpu).reg 12#5 = _ := args.table
    rw [h]
    exact read_grant _ _ call.pool.valid call.poolAligned
      (fun p h => call.sum_access.read p 1 (call.pool.read p h)) off even
      (by change off + 8 ≤ 136; omega)
  · have h : (sumEntry call.cpu).reg 13#5 = _ := args.result
    rw [h]
    exact call.stack_write_grant call.sum_access 32 32 (by decide) (by decide) off even fits

private theorem final_step_access (s : CPU) : AccessPreserved (finalEntry s).mem (afterFinal s).mem :=
  poly_access ScalarMul.RISCV64.program (finalEntry s)

attribute [local irreducible] afterFinal finalEntry ScalarMul.RISCV64.reordered

theorem Invocation.final_child_grants {base : Addr} (call : Invocation base) :
    Crypto.P256.ModMul.RISCV64.CallGrants (ScalarMul.RISCV64.reordered (finalEntry call.cpu)) := by
  have g := call.final_footprint
  have access := call.final_access
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro off even fits <;> rw [ScalarMul.RISCV64.reorder_memory]
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (finalEntry call.cpu).mem) (congrArg Region.base g.left)).trans
      (call.stack_read_grant access 32 32 (by decide) (by decide) off even fits)
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (finalEntry call.cpu).mem) (congrArg Region.base g.right)).trans
      (call.stack_read_grant access 64 32 (by decide) (by decide) off even fits)
  · have atTable : (ScalarMul.RISCV64.reordered (finalEntry call.cpu)).reg 13 = (poolRegion base).base := by
      have loc := congrArg Region.base g.header
      simpa only [regionSlice, BitVec.add_zero] using loc
    rw [atTable]
    exact read_grant _ _ call.pool.valid call.poolAligned
      (fun p h => access.read p 1 (call.pool.read p h)) off even (by change off + 8 ≤ 136; omega)
  · exact (congrArg (fun p : Addr => (Access.write (p + BitVec.ofNat 64 off) .double).permitted
      (finalEntry call.cpu).mem) (congrArg Region.base g.result)).trans
      (write_grant _ _ call.outputValid call.outputAligned
        (fun p h => access.write p 1 (call.outputWrite p h)) off even fits)
  · exact (congrArg (fun p : Addr => (Access.read (p + BitVec.ofNat 64 off) .double).permitted
      (finalEntry call.cpu).mem) (congrArg Region.base g.stack)).trans
      (call.stack_read_grant access 0 32 (by decide) (by decide) off even fits)
  · exact (congrArg (fun p : Addr => (Access.write (p + BitVec.ofNat 64 off) .double).permitted
      (finalEntry call.cpu).mem) (congrArg Region.base g.stack)).trans
      (call.stack_write_grant access 0 32 (by decide) (by decide) off even fits)

theorem Invocation.final_grants {base : Addr} (call : Invocation base) :
    DataGrants ScalarMul.RISCV64.program (finalEntry call.cpu) :=
  ScalarMul.RISCV64.nativeGrants _ call.final_child_grants

private theorem literal_events (s : CPU) :
    Crypto.Poly1305.RISCV64.dataEvents Fragment.final.code s =
      ([32, 40, 48, 56] : List Nat).map (fun off => .write (s.reg 2#5 + BitVec.ofNat 64 off) .double) := by
  open Crypto.Poly1305.RISCV64 in
  simp (config := {decide := true}) [Fragment.code, finalArgs, move, addr, jump, scalar, dataEvents, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write,
    Crypto.RISCV64.reg_put]

theorem Invocation.final_args_grants {base : Addr} (call : Invocation base) :
    DataGrants Fragment.final.code (afterSum call.cpu) := by
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [literal_events]
  intro a recorded
  obtain ⟨off, present, rfl⟩ := List.mem_map.mp recorded
  have bounded : off + 8 ≤ 128 ∧ off % 8 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl <;> decide
  have sp : (afterSum call.cpu).reg 2#5 = _ := call.sum_run.stack
  rw [sp]
  exact call.stack_write_grant call.literal_access 32 128 (by decide) (by decide) off bounded.2 bounded.1

private theorem marker_preserves (s : CPU) :
    ((addr 10 0 0 2).step s).mem = s.mem ∧
    ((addr 10 0 0 2).step s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [addr, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put]

private theorem release_data (s : CPU)
    (slots : ∀ slot ∈ frameSlots, (Access.read
      (((addr 10 0 0 2).step s).reg 2#5 + Crypto.Poly1305.RISCV64.savedOffset 128 slot) .double).permitted
        ((addr 10 0 0 2).step s).mem = true) :
    Crypto.AES128CTR.RISCV64.DataGrants (release.map Crypto.AES128CTR.RISCV64.Op.core) s := by
  simp only [release, List.map_cons, Crypto.AES128CTR.RISCV64.DataGrants]
  exact ⟨rfl, Crypto.AES128CTR.RISCV64.caller_leave_data _ 128 slots⟩

theorem Invocation.release_grants {base : Addr} (call : Invocation base) :
    Crypto.AES128CTR.RISCV64.DataGrants (release.map Crypto.AES128CTR.RISCV64.Op.core) (afterFinal call.cpu) := by
  obtain ⟨_, final⟩ := call.final_run
  let s := afterFinal call.cpu
  let mark := addr 10 0 0 2
  let state := mark.step s
  have same : state.mem = s.mem := (marker_preserves s).1
  have stack : state.reg 2#5 = (localRegion call.cpu).base :=
    (marker_preserves s).2.trans final.stack
  have access : AccessPreserved call.cpu.mem state.mem :=
    same.symm ▸ call.final_access.trans (final_step_access call.cpu)
  have slotRead : ∀ slot ∈ frameSlots, (Access.read
      (state.reg 2#5 + Crypto.Poly1305.RISCV64.savedOffset 128 slot) .double).permitted state.mem = true := by
    intro slot present
    have checked : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
    have fit : slot.index < 13 := of_decide_eq_true (List.all_eq_true.mp checked slot present)
    rw [stack, Crypto.Poly1305.RISCV64.savedOffset]
    change (Access.read ((stackRegion call.cpu).base + BitVec.ofNat 64 32 +
      BitVec.ofNat 64 (128 + 8 * slot.index)) .double).permitted state.mem = true
    have addr : (stackRegion call.cpu).base + 32#64 + 128#64 = (stackRegion call.cpu).base + 160#64 := by
      bv_omega
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, addr]
    exact call.stack_read_grant access 160 104 (by decide) (by decide) (8 * slot.index) (by omega) (by omega)
  exact release_data s slotRead

end Crypto.Ed25519.ScalarReduce.RISCV64
