import Proofs.BlsKeyValidatePoint.RISCVExecution

set_option maxRecDepth 20000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine OpSchedule)

def NoWrite (events : List Access) (p : Addr) : Prop :=
  ∀ a ∈ events, ¬ (memoryEvent a).writes p

private theorem instruction_frame (op : Instruction) (s : CPU) (p : Addr)
    (h : NoWrite (op.op.accesses s) p) : (op.step s).mem.cells p = s.mem.cells p := by
  rcases op with ⟨op, bytes⟩
  cases op
  case store w r b o =>
    let base := s.reg b + o
    have outside : w.bytes ≤ (p - base).toNat := by
      by_contra! near
      apply h (.write base w) (by simp [Crypto.RISCV64.Op.accesses, base])
      exact ⟨_, near, (Crypto.ARM64.Imported.address_reconstruct base p).symm⟩
    change (w.store s.mem base (s.reg r)).cells p = s.mem.cells p
    cases w with
    | byte =>
      have ne : p ≠ base := by
        intro same
        subst p
        simp [Width.bytes] at outside
      simp [Width.store, Arm64.Memory.write8, ne]
    | word => exact Crypto.ARM64.Imported.write32_cells_outside s.mem base p _ outside
    | double => exact Crypto.ARM64.Imported.write64_cells_outside s.mem base p _ outside
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

private theorem hmac_frame (op : Crypto.HMACSHA256.RISCV64.Op) (s : CPU) (p : Addr)
    (h : NoWrite (op.accesses s) p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | scalar i =>
    exact instruction_frame i s p (fun a ha => h a (List.mem_cons_of_mem _ ha))
  | _ => rfl

private theorem chacha_frame (op : Crypto.ChaCha20.RISCV64.Op) (s : CPU) (p : Addr)
    (h : NoWrite (op.accesses s) p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core i => exact hmac_frame i s p h
  | _ => rfl

private theorem poly_frame (op : Crypto.Poly1305.RISCV64.Op) (s : CPU) (p : Addr)
    (h : NoWrite (op.accesses s) p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core i => exact chacha_frame i s p h
  | _ => rfl

private theorem aes_frame (op : Crypto.AES128CTR.RISCV64.Op) (s : CPU) (p : Addr)
    (h : NoWrite (op.accesses s) p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core i => exact poly_frame i s p h
  | branchNonnegative => simp only [Crypto.AES128CTR.RISCV64.Op.step]; split <;> rfl
  | _ => rfl

private theorem exponent_frame (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU) (p : Addr)
    (h : NoWrite (op.accesses s) p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core i => exact poly_frame i s p h
  | branchSigned => simp only [Crypto.BlsFpPow.RISCV64.Op.step]; split <;> rfl
  | _ => rfl

theorem Projection.frame {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe) (op : α) (s : CPU) (p : Addr)
    (h : NoWrite (observe op s) p) : (apply op s).mem.cells p = s.mem.cells p := by
  cases checked with
  | aes => exact aes_frame op s p h
  | poly => exact poly_frame op s p h
  | exponent => exact exponent_frame op s p h
  | scalar =>
    cases op with
    | core i => exact aes_frame i s p h
    | _ => rfl

private theorem segment_frame {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {m n : Machine} {s t : CPU}
    {events : List (List Access)} (checked : Projection α project width apply observe)
    (run : OpSchedule project width apply observe env tick m s events n t) (p : Addr) (hold : P p)
    (outside : ∀ e ∈ events, NoWrite e p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    have later := ih (fun e h => outside e (List.mem_cons_of_mem _ h))
    have curr := checked.frame op (s.write (env.advance tick s)) p (outside _ List.mem_cons_self)
    exact later.trans (curr.trans (env.preserves tick s p hold).symm)

theorem NativeRun.frame {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : NativeRun env tick m s events n t) (p : Addr) (hold : P p)
    (outside : ∀ e ∈ events, NoWrite e p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | segment checked path rest ih =>
    exact (ih (fun e h => outside e (List.mem_append_right _ h))).trans
      (segment_frame checked path p hold (fun e h => outside e (List.mem_append_left _ h)))

theorem Projection.grants {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe) (op : α) (s : CPU) (p : Addr) :
    (apply op s).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → (apply op s).mem.canRead p 1 = true) := by
  have aes (op : Crypto.AES128CTR.RISCV64.Op) :
      (op.step s).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
        (s.mem.canRead p 1 = true → (op.step s).mem.canRead p 1 = true) := by
    refine ⟨?_, op.keeps_read s p 1⟩
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, op.permissions]
  cases checked with
  | aes => exact aes op
  | poly => exact op.memory_grants s p 1
  | scalar =>
    cases op with
    | core i => exact aes i
    | shiftRight => exact ⟨rfl, id⟩
  | exponent =>
    cases op with
    | core i => exact i.memory_grants s p 1
    | shiftNibble => exact ⟨rfl, id⟩
    | branchSigned branch off =>
      simp only [Crypto.BlsFpPow.RISCV64.Op.step]
      split <;> exact ⟨rfl, id⟩

private theorem segment_grants {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {m n : Machine} {s t : CPU}
    {events : List (List Access)} (checked : Projection α project width apply observe)
    (run : OpSchedule project width apply observe env tick m s events n t) (p : Addr) (hold : P p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction run with
  | nil => exact ⟨rfl, id⟩
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    have window : Crypto.ARM64.Imported.CellsOnRange (env.advance tick s) s.mem p 1 := by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using (env.preserves tick s p hold).symm
    have write := Crypto.ARM64.Imported.canWrite_cells_eq _ _ _ _ window
    have read := Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ window
    have opProof := checked.grants op (s.write (env.advance tick s)) p
    exact ⟨ih.1.trans (opProof.1.trans write), fun before => ih.2 (opProof.2 (read.trans before))⟩

theorem NativeRun.grants {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)} (run : NativeRun env tick m s events n t)
    (p : Addr) (hold : P p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction run with
  | nil => exact ⟨rfl, id⟩
  | segment checked path rest ih =>
    have here := segment_grants checked path p hold
    exact ⟨ih.1.trans here.1, fun h => ih.2 (here.2 h)⟩

#print axioms NativeRun.frame

end Crypto.BlsKeyValidatePoint.RISCV64
