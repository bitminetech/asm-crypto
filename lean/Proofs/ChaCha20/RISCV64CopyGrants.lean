import Proofs.ChaCha20.RISCV64LinkedExecution

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

theorem copy_guard_accesses (w : CopyWidth) (s : CPU) : dataObservations w.guard s = [] := by
  cases w <;> rfl

private def copyWidth : CopyWidth → Width
  | .word => .double
  | .byte => .byte

set_option maxHeartbeats 4900000 in
theorem copy_accesses (w : CopyWidth) (s : CPU) :
    dataObservations w.copy s =
      [.read (source s) (copyWidth w), .read (scratch s) (copyWidth w), .write (target s) (copyWidth w)] := by
  cases w <;>
    simp (config := { decide := true }) [dataObservations, CopyWidth.copy, CopyWidth.bytes, copyWidth,
      Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, xorScalar, Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, source, scratch, target,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Vector.getElem_set]

structure CopyGrants (w : CopyWidth) (n : Nat) (s : CPU) (memory : Arm64.Memory) : Prop where
  sourceAlign : (source s).toNat % w.bytes = 0
  scratchAlign : (scratch s).toNat % w.bytes = 0
  targetAlign : (target s).toNat % w.bytes = 0
  sourceRead : ∀ i < w.bytes * n, memory.canRead (atByte (source s) i) 1 = true
  scratchRead : ∀ i < w.bytes * n, memory.canRead (atByte (scratch s) i) 1 = true
  targetWrite : ∀ i < w.bytes * n, memory.canWrite (atByte (target s) i) 1 = true

private theorem copy_granted {w : CopyWidth} {n : Nat} {s : CPU} {m : Arm64.Memory} (entry : CopyGrants w (n + 1) s m) :
    ∀ a ∈ dataObservations w.copy s, a.permitted m = true := by
  have width : (copyWidth w).bytes = w.bytes := by cases w <;> rfl
  have subrange (i : Nat) (hi : i < w.bytes) : i < w.bytes * (n + 1) := by
    rw [Nat.mul_succ]
    omega
  have src := caller_read_of_bytes m (source s) w.bytes (fun i hi => entry.sourceRead i (subrange i hi))
  have buf := caller_read_of_bytes m (scratch s) w.bytes (fun i hi => entry.scratchRead i (subrange i hi))
  have dst := caller_write_of_bytes m (target s) w.bytes (fun i hi => entry.targetWrite i (subrange i hi))
  intro a seen
  rw [copy_accesses] at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl <;>
    simp only [Access.permitted, width, beq_iff_eq, Bool.and_eq_true]
  · exact ⟨entry.sourceAlign, src⟩
  · exact ⟨entry.scratchAlign, buf⟩
  · exact ⟨entry.targetAlign, dst⟩

private theorem advance_aligned (w : CopyWidth) (p : Addr) (h : p.toNat % w.bytes = 0) :
    (atByte p w.bytes).toNat % w.bytes = 0 := by
  cases w <;> simp only [CopyWidth.bytes] at h ⊢
  · rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · omega

private theorem advance_grants {w : CopyWidth} {n : Nat} {s : CPU} {m : Arm64.Memory}
    (entry : CopyGrants w (n + 1) s m) :
    CopyGrants w n (execute w.copy s) m := by
  have result := copy_step w s
  have src : source (execute w.copy s) = atByte (source s) w.bytes := result.2.1
  have dst : target (execute w.copy s) = atByte (target s) w.bytes := result.2.2.1
  have buf : scratch (execute w.copy s) = atByte (scratch s) w.bytes := result.2.2.2.1
  have position (i : Nat) (hi : i < w.bytes * n) : w.bytes + i < w.bytes * (n + 1) := by
    rw [Nat.mul_succ]
    omega
  refine ⟨by rw [src]; exact advance_aligned w _ entry.sourceAlign,
    by rw [buf]; exact advance_aligned w _ entry.scratchAlign,
    by rw [dst]; exact advance_aligned w _ entry.targetAlign, ?_, ?_, ?_⟩
  · intro i hi
    rw [src, atByte_add]
    exact entry.sourceRead _ (position i hi)
  · intro i hi
    rw [buf, atByte_add]
    exact entry.scratchRead _ (position i hi)
  · intro i hi
    rw [dst, atByte_add]
    exact entry.targetWrite _ (position i hi)

private theorem guard_grants {w : CopyWidth} {n : Nat} {s : CPU} {m : Arm64.Memory} (entry : CopyGrants w n s m) :
    CopyGrants w n (execute w.guard s) m := by
  have g := copy_guard w s
  exact ⟨g.2.1.symm ▸ entry.sourceAlign, g.2.2.2.1.symm ▸ entry.scratchAlign, g.2.2.1.symm ▸ entry.targetAlign,
    fun i hi => by rw [g.2.1]; exact entry.sourceRead _ hi,
    fun i hi => by rw [g.2.2.2.1]; exact entry.scratchRead _ hi,
    fun i hi => by rw [g.2.2.1]; exact entry.targetWrite _ hi⟩

private theorem execute_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

attribute [local irreducible] execute

theorem copy_data_granted (w : CopyWidth) (n : Nat) (s : CPU) (m : Arm64.Memory) (entry : CopyGrants w n s m) :
    ∀ a ∈ dataObservations (copyPath w n) s, a.permitted m = true := by
  induction n generalizing s with
  | zero => simp only [copyPath, copy_guard_accesses, List.not_mem_nil, false_implies, implies_true]
  | succ n ih =>
    let guard := execute w.guard s
    let next := execute w.copy guard
    have h : CopyGrants w (n + 1) guard m := guard_grants entry
    rw [copyPath, data_observations_append (w.guard ++ w.copy), data_observations_append w.guard,
      copy_guard_accesses, List.nil_append, execute_append]
    intro a seen
    rcases List.mem_append.mp seen with here | later
    · exact copy_granted h a here
    · exact ih next (advance_grants h) a later

end Crypto.ChaCha20.RISCV64
