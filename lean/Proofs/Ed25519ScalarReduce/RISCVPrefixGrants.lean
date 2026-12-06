import Proofs.Ed25519ScalarReduce.RISCVLowerGrants
import Proofs.Ed25519ScalarReduce.RISCVSail
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

open Crypto.RISCV64 (Addr CPU Access Instruction)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlots)

theorem Invocation.prologue_grants {base : Addr} (call : Invocation base) :
    DataGrants (callerEnter 128) call.cpu := by
  apply data_grants_of_events
  rw [caller_enter_data]
  intro a present
  obtain ⟨slot, hit, rfl⟩ := List.mem_map.mp present
  have checked : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
  have range : slot.index < 13 := of_decide_eq_true (List.all_eq_true.mp checked slot hit)
  have stack : reservedStack call.cpu 128 = (stackRegion call.cpu).base + BitVec.ofNat 64 32 := by
    change call.cpu.reg 2 - 240#64 = call.cpu.reg 2 - 272#64 + 32#64
    bv_omega
  rw [stack, savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact write_grant _ _ call.stack.valid call.stack_base_alignment call.stackWrite _
    (by omega) (by change 32 + (128 + 8 * slot.index) + 8 ≤ 272; omega)

theorem copy_events (s : CPU) (i : Nat) : dataEvents (copyWord i) s =
    [.read (sourceAddress s i) .double, .write (s.reg 2 + BitVec.ofNat 64 (8 * i)) .double] := by
  simp (config := {decide := true}) [dataEvents, copyWord, sourceAddress, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]

private theorem snapshot_permissions (s : CPU) (n : Nat) (p : Addr) (bytes : Nat) :
    (execute (snapshots n) (captured s)).mem.canWrite p bytes = s.mem.canWrite p bytes ∧
      (s.mem.canRead p bytes = true → (execute (snapshots n) (captured s)).mem.canRead p bytes = true) := by
  have first := execute_grants (callerEnter 128) s p bytes
  have second := execute_grants capture (framed s) p bytes
  have third := execute_grants (snapshots n) (captured s) p bytes
  exact ⟨third.1.trans (second.1.trans first.1), fun h => third.2 (second.2 (first.2 h))⟩

private theorem keep_data_permission {s t : CPU}
    (same : ∀ p bytes, t.mem.canWrite p bytes = s.mem.canWrite p bytes ∧
      (s.mem.canRead p bytes = true → t.mem.canRead p bytes = true))
    (p : Addr) (read : (Access.read p .double).permitted s.mem = true)
    (q : Addr) (write : (Access.write q .double).permitted s.mem = true) :
    (Access.read p .double).permitted t.mem = true ∧ (Access.write q .double).permitted t.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true] at read write ⊢
  exact ⟨⟨read.1, (same _ _).2 read.2⟩, ⟨write.1, (same _ _).1.trans write.2⟩⟩

private theorem Invocation.snapshot_data {base : Addr} (call : Invocation base) (n : Nat) (fits : n ≤ 8) :
    DataGrants (snapshots n) (captured call.cpu) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [snapshots_append, dataGrants_append]
    refine ⟨ih (by omega), ?_⟩
    apply data_grants_of_events
    let mid := execute (snapshots n) (captured call.cpu)
    have frames := call.captured_fields
    have input : mid.reg 10 = call.cpu.reg 10 :=
      (snapshots_keeps _ _ 10 (by decide)).trans frames.input
    have stack : mid.reg 2 = (localRegion call.cpu).base :=
      (snapshots_keeps _ _ 2 (by decide)).trans frames.stack
    have src : sourceAddress mid n = (inputRegion call.cpu).base + BitVec.ofNat 64 (8 * n) := by
      rw [sourceAddress, input]
      rfl
    have dst : mid.reg 2 + BitVec.ofNat 64 (8 * n) =
        (stackRegion call.cpu).base + BitVec.ofNat 64 (32 + 8 * n) := by
      rw [stack]
      change (stackRegion call.cpu).base + BitVec.ofNat 64 32 + BitVec.ofNat 64 (8 * n) = _
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have inputAccess := read_grant _ _ call.input.valid call.inputAligned call.input.read (8 * n)
      (by omega) (by change 8 * n + 8 ≤ 64; omega)
    have stackAccess := write_grant _ _ call.stack.valid call.stack_base_alignment call.stackWrite (32 + 8 * n)
      (by omega) (by change 32 + 8 * n + 8 ≤ 272; omega)
    have rights := keep_data_permission (snapshot_permissions call.cpu n) _ inputAccess _ stackAccess
    rw [copy_events mid n, src, dst]
    intro a hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact rights.1
    · exact rights.2

private theorem execute_concat (l r : List Op) (s : CPU) :
    execute (l ++ r) s = execute r (execute l s) :=
  List.foldl_append

private theorem capture_grants (s : CPU) : DataGrants capture s :=
  ⟨rfl, rfl, rfl, trivial⟩

private theorem lower_argument_grants (s : CPU) : DataGrants mulLowerArgs s :=
  ⟨rfl, rfl, rfl, rfl, trivial⟩

private theorem jump_grants (s : CPU) (delta : Addr) : DataGrants [jump delta] s :=
  ⟨rfl, trivial⟩

attribute [local irreducible] execute captured framed

theorem Invocation.first_fragment_grants {base : Addr} (call : Invocation base) :
    DataGrants Fragment.first.code call.cpu := by
  have capturedNow : execute (callerEnter 128 ++ capture) call.cpu = captured call.cpu := by
    rw [execute_concat, captured, framed]
  have setupData : DataGrants setup call.cpu := by
    rw [setup_shape, dataGrants_append, capturedNow]
    exact ⟨(dataGrants_append _ _ _).mpr ⟨call.prologue_grants, capture_grants _⟩,
      call.snapshot_data 8 (by decide)⟩
  unfold Fragment.code
  rw [dataGrants_append, dataGrants_append]
  exact ⟨⟨setupData, lower_argument_grants _⟩, jump_grants _ _⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
