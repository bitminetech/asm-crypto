import Proofs.Ed25519PublicKey.RISCV64NativeLocality
import Proofs.ARM64.ImportedCellFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open LeanRV64D (instruction)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (SameCellsOn read32_of_cells canExec_cells_eq)
open Crypto.X25519.Invert.RISCV64 (operands_retire)

def NativeOp.valid : NativeOp → Bool
  | .core op => Crypto.X25519.Invert.RISCV64.valid op
  | .orImmediate .. => true

private theorem native_retires {m : Machine} {s : CPU} {ast : instruction} {op : NativeOp}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : op.valid = true) (mem : OperandMemory s (op.accesses s))
    (project : nativeInstruction (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  unfold nativeInstruction at project
  split at project
  next imm src dst astShape =>
    have shape := Option.some.inj project
    subst op
    cases src
    cases dst
    dsimp only at astShape
    rw [astShape]
    exact or_immediate_retires m s view _ _ _
  next notOri =>
    cases op with
    | orImmediate dst src imm =>
      cases parsed : Crypto.X25519.Invert.RISCV64.instruction (4, ast) <;>
        simp [NativeOp.width, parsed] at project
    | core op =>
      cases parsed : Crypto.X25519.Invert.RISCV64.instruction (op.width, ast) with
      | none => simp [NativeOp.width, parsed] at project
      | some found =>
        have one : found = op := by simpa [NativeOp.width, parsed] using project
        rw [one] at parsed
        exact operands_retire board view even legal mem parsed

private theorem instructionBits_cells {s t : CPU} (samePC : s.pc = t.pc)
    (held : ∀ j : Fin 4, s.mem.cells (s.pc + BitVec.ofNat 64 j.val) =
      t.mem.cells (s.pc + BitVec.ofNat 64 j.val)) :
    instructionBits s.mem s.pc = instructionBits t.mem t.pc := by
  have low : s.mem.read16 s.pc = t.mem.read16 s.pc := by
    have a : s.mem.cells s.pc = t.mem.cells s.pc := by simpa using held ⟨0, by decide⟩
    have b : s.mem.cells (s.pc + 1#64) = t.mem.cells (s.pc + 1#64) := held ⟨1, by decide⟩
    simp only [Arm64.Memory.read16, Arm64.Memory.read8, BitVec.add_zero, a, b]
  have full := read32_of_cells s.pc held
  rw [← samePC, instructionBits, instructionBits, low, full]

/-- The exact upstream AST and permission witnesses for one native instruction.
The decoder certificate is uniform over supported Sail boards and uses the
actual code bytes at the current PC. -/
structure BorrowedInstruction (P : Addr → Prop) (s : CPU) (op : NativeOp) : Prop where
  code : ∀ j < 4, P (s.pc + BitVec.ofNat 64 j)
  fetch : FetchPlacement s.mem s.pc
  decoded : ∀ m : Machine, DecodeProfile m → ∃ ast,
    decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
    nativeInstruction (op.width, ast) = some op
  permitted : OperandMemory s (op.accesses s)
  within : ∀ a ∈ op.accesses s, a.Within P
  valid : op.valid = true

private theorem operandMemory_agrees {P : Addr → Prop} {s t : CPU} {op : NativeOp}
    (agree : BorrowAgreement P s t) (mem : OperandMemory s (op.accesses s))
    (within : ∀ a ∈ op.accesses s, a.Within P) : OperandMemory t (op.accesses t) := by
  rw [← op.accesses_agree agree]
  refine ⟨?_, mem.placed⟩
  apply List.all_eq_true.mpr
  intro a whose
  rw [← a.permitted_agrees s.mem t.mem P agree.memory (within a whose)]
  exact List.all_eq_true.mp mem.permitted a whose

theorem BorrowedInstruction.transport {P : Addr → Prop} {s t : CPU} {op : NativeOp}
    (proof : BorrowedInstruction P s op) (agree : BorrowAgreement P s t) :
    BorrowedInstruction P t op := by
  have cells (j : Nat) (hj : j < 4) := agree.memory _ (proof.code j hj)
  have sameBits := instructionBits_cells agree.pc (fun j => cells j.val j.isLt)
  have room : FetchPlacement t.mem t.pc := by
    rw [← agree.pc]
    obtain ⟨even, window, exec⟩ := proof.fetch
    exact ⟨even, window, (canExec_cells_eq s.mem t.mem _ _ cells).symm.trans exec⟩
  exact ⟨fun j hj => agree.pc ▸ proof.code j hj, room,
    fun m board => sameBits ▸ proof.decoded m board,
    operandMemory_agrees agree proof.permitted proof.within,
    fun a seen => proof.within a ((op.accesses_agree agree) ▸ seen), proof.valid⟩

inductive BorrowedSailTrace (P : Addr → Prop) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : BorrowedSailTrace P s [] s
  | step {s out op events} :
    BorrowedInstruction P s op →
    BorrowedSailTrace P (op.step s) events out →
    BorrowedSailTrace P s (op.accesses s :: events) out

set_option maxRecDepth 8192 in
theorem BorrowedSailTrace.schedule {P : Addr → Prop} {s out events} (path : BorrowedSailTrace P s events out)
    (env : MemorySchedule P) (tick : Nat) (t : CPU) (same : BorrowAgreement P s t)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ next actual, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m t events next actual ∧
      StateAgrees next actual ∧ BorrowAgreement P out actual ∧ SystemRegistersAgree m next := by
  induction path generalizing tick t m with
  | nil => exact ⟨m, t, .nil _ _ _, view, same, fun _ _ => rfl⟩
  | @step s out op events proof rest ih =>
    let cur := t.write (env.advance tick t)
    let resumed := resumeRAM m cur.mem
    have agree : BorrowAgreement P s cur := same.trans ⟨rfl, rfl, env.preserves tick t⟩
    have current := proof.transport agree
    have board' : ScalarBoard resumed := board.replaceRAM _
    have state : StateAgrees resumed cur := resumeRAM_registers m t _ view.regs
    obtain ⟨ast, decode, project⟩ := current.decoded resumed board'.decode
    obtain ⟨after, retire, next, stable⟩ := native_retires board' state current.fetch.1
      current.valid current.permitted project
    have step := stepScalar_of_fetch (board'.fetch state.regs.pc state.ram current.fetch) decode board'.compressed retire
    have afterAgreement := op.step_agrees agree proof.within
    obtain ⟨result, final, schedule, relation, cells, system⟩ :=
      ih (tick + 1) (op.step cur) afterAgreement after (board'.of_system stable) next
    have run := OpSchedule.cons (env := env) (tick := tick) (s := t) decode project step schedule
    rw [← op.accesses_agree agree] at run
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨result, final, run, relation, cells, resumedRegisters.trans (stable.trans system)⟩

theorem borrowedFetchOnly {s : CPU} {op : NativeOp} {scope : Crypto.Baseline.BorrowScope}
    (fetch : FetchPlacement s.mem s.pc)
    (observed : op.accesses s = [.fetch s.pc 4])
    (legal : op.valid = true)
    (decoded : ∀ m : Machine, DecodeProfile m → ∃ ast,
      decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      nativeInstruction (op.width, ast) = some op)
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (op.step s) := by
  have code (j : Nat) (bound : j < 4) : scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp fetch.2.2 j bound)
  have ready : BorrowedInstruction scope.protected s op := by
    refine ⟨code, fetch, decoded, ⟨?_, ?_⟩, ?_, legal⟩
    · rw [observed]
      simp [Access.permitted, fetch.1, fetch.2.2]
    · intro a present data
      rw [observed] at present
      obtain rfl := List.mem_singleton.mp present
      cases data
    · intro a present
      rw [observed] at present
      obtain rfl := List.mem_singleton.mp present
      exact code
  rw [← observed]
  exact .step ready (.nil _)

end Crypto.Ed25519.PublicKey.RISCV64
