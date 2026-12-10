import Proofs.BlsFpPow.RISCVStandardWrapper
import Proofs.BlsFpPow.RISCVSerial

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op)

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (DecodedBytes byteLength)

inductive Serial (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Serial base s [] s
  | step {s out : CPU} {op : Op} {off : Nat} {tail : List (List Access)}
      (decoded : DecodedBytes decodeChunk Op.width Crypto.BlsFpPow.Standard.riscvInstructions 0 off op)
      (pc : s.pc = base + BitVec.ofNat 64 off)
      (loaded : Code base s)
      (placement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
      (operands : OperandMemory s (op.accesses s))
      (rest : Serial base (op.step s) tail out) :
    Serial base s (op.accesses s :: tail) out

theorem Serial.append {base : Addr} {s t out : CPU} {first last : List (List Access)}
    (before : Serial base s first t) (after : Serial base t last out) :
    Serial base s (first ++ last) out := by
  induction before with
  | nil => exact after
  | step decoded pc loaded place operands _ ih => exact .step decoded pc loaded place operands (ih after)

theorem Serial.keeps_code {base location : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) {bytes : List (Array UInt8)}
    (loaded : Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) location bytes)
    (readonly : ∀ i < byteLength bytes, (s.mem.perm (location + BitVec.ofNat 64 i)).x = true) :
    Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (t.mem.read8 p)) location bytes := by
  induction run with
  | nil => exact loaded
  | @step s out op off later _ _ _ _ grants _ ih =>
    apply ih
    · intro i hi
      let addr := location + BitVec.ofNat 64 i
      have safe : ((s.mem.perm addr).w && !(s.mem.perm addr).x) = false := by simp [addr, readonly i hi]
      exact (congrArg UInt8.ofBitVec (read8_of_cell addr (op.protected_cell s addr grants.permitted safe))).trans (loaded i hi)
    · intro i hi
      rw [op.permissions]
      exact readonly i hi

theorem Serial.keeps_permission {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (addr : Addr) : t.mem.perm addr = s.mem.perm addr := by
  induction run with
  | nil => rfl
  | @step s out op off later _ _ _ _ _ _ ih => exact ih.trans (op.permissions s addr)

theorem Serial.scheduled {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) {P : Addr → Prop} (env : MemorySchedule P)
    (codeWithin : ∀ i < byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2, P (base + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ events, ∀ a ∈ group, a.Within P) (tick : Nat) (t : CPU)
    (initial : BorrowAgreement P s t) :
    ∃ actual, WrapperSchedule base env tick t events actual ∧ BorrowAgreement P out actual := by
  induction run generalizing tick t with
  | nil => exact ⟨_, .nil _ _, initial⟩
  | @step s out op off tail decoded pc loaded placed operands rest ih =>
    let live := t.write (env.advance tick t)
    have agreement : BorrowAgreement P s live := initial.trans ⟨rfl, rfl, env.preserves tick t⟩
    have seen : op.accesses s = op.accesses live := op.accesses_agree agreement
    have inside : ∀ a ∈ op.accesses s, a.Within P := borrowed _ List.mem_cons_self
    have later : ∀ group ∈ tail, ∀ a ∈ group, a.Within P :=
      fun e h => borrowed e (List.mem_cons_of_mem _ h)
    have code : Code base live := by
      intro i fits
      have unchanged := agreement.memory _ (codeWithin i (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged.symm)).trans (loaded i fits)
    have place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base live.mem := by
      refine ⟨placed.window, ?_, placed.packed⟩
      rw [← canExec_cells_eq s.mem live.mem base (byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2)
        (fun i fits => agreement.memory _ (codeWithin i fits))]
      exact placed.executable
    have grants : OperandMemory live (op.accesses live) := by
      rw [← seen]
      refine ⟨List.all_eq_true.mpr ?_, operands.placed⟩
      intro a h
      rw [← a.permitted_agrees s.mem live.mem P agreement.memory (inside a h)]
      exact List.all_eq_true.mp operands.permitted a h
    have atInstruction : t.pc = base + BitVec.ofNat 64 off := initial.pc.symm.trans pc
    obtain ⟨finished, execution, related⟩ := ih later (tick + 1) (op.step live) (op.step_agrees agreement inside)
    have step := WrapperSchedule.step decoded atInstruction code place grants execution
    exact ⟨finished, seen.symm ▸ step, related⟩

end Crypto.BlsFpPow.RISCV64.Standard
