import Proofs.BlsFp2SignBit.RISCVStandardBorrow

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width Instruction memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.ARM64.Imported (address_reconstruct cells_write8_outside write32_cells_outside write64_cells_outside)

private theorem store_outside (w : Width) (m : Arm64.Memory) (address value p : Addr)
    (apart : w.bytes ≤ (p - address).toNat) : (w.store m address value).cells p = m.cells p := by
  cases w with
  | byte =>
    apply cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at apart
  | word => exact write32_cells_outside _ _ _ _ apart
  | double => exact write64_cells_outside _ _ _ _ apart

private theorem instruction_outside (i : Instruction) (s : CPU) (p : Addr)
    (apart : ∀ a ∈ i.observations s, ¬(memoryEvent a).writes p) :
    (i.step s).mem.cells p = s.mem.cells p := by
  rcases i with ⟨op, len⟩
  cases op
  case store w src rs off =>
    apply store_outside
    by_contra none
    have here : (p - (s.reg rs + off)).toNat < w.bytes := by omega
    have access : Access.write (s.reg rs + off) w ∈ (⟨.store w src rs off, len⟩ : Instruction).observations s := by
      simp [Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses]
    apply apart _ access
    exact ⟨_, here, (address_reconstruct (s.reg rs + off) p).symm⟩
  case branch b x y off => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

private theorem op_outside (i : Op) (s : CPU) (p : Addr)
    (apart : ∀ a ∈ i.accesses s, ¬(memoryEvent a).writes p) :
    (i.step s).mem.cells p = s.mem.cells p := by
  cases i with
  | mul | sltu => rfl
  | core i =>
    cases i with
    | addImmediateWord => rfl
    | core i =>
      cases i with
      | jal | sub | lui => rfl
      | scalar i => exact instruction_outside i s p apart

theorem replay_outside {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {seen : List (List Access)} (run : Replay bytes base s ops seen t) (p : Addr)
    (apart : ∀ e ∈ seen, ∀ a ∈ e, ¬(memoryEvent a).writes p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t i ops tail _ _ _ ih =>
    exact (ih (fun e here a h => apart e (List.mem_cons_of_mem _ here) a h)).trans
      (op_outside i s p (fun a here => apart _ List.mem_cons_self a here))

theorem replay_permissions {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {seen : List (List Access)} (run : Replay bytes base s ops seen t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t i ops tail _ _ _ ih => exact ih.trans (i.permissions s p)

theorem LinkedRun.outside {base : Addr} {s t : CPU} {seen : List (List Access)}
    (run : LinkedRun base s seen t) (p : Addr) (apart : ∀ e ∈ seen, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | segment head _ ih =>
    exact (ih (fun e h a ha => apart e (List.mem_append_right _ h) a ha)).trans
      (replay_outside head p (fun e h a ha => apart e (List.mem_append_left _ h) a ha))

theorem LinkedRun.permissions {base : Addr} {s t : CPU} {seen : List (List Access)}
    (run : LinkedRun base s seen t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | done => rfl
  | segment head _ ih => exact ih.trans (replay_permissions head p)

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
