import Proofs.KzgComputeCells.RISCVDual

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (observations fragment_replay)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.Kzg.FrFromDigest.RISCV64 (phase_grants savedReg)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg enteredFrame_sp frameSlot epilogue_restores restoredFrame_memory)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.Kzg.FrFromBytes.RISCV64 (encode)
open Crypto.Kzg.FrFromDigest.RISCV64 (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem)
open Parser (read_limbs_view cells_view_exclusive)
open Crypto.RISCV64.SailPort (readGpr SystemRegistersAgree)
open private entry_fixed from Proofs.KzgBlobToPoly.RISCVFinish

theorem serial_continue {base : Addr} (c : Invocation base)
    {stop : CPU} {middle : List (List Access)}
    (work : LoopResult c (entered c.cpu) stop 0 middle) :
    SerialResult c (returned stop) (observations enter c.cpu ++ middle ++ observations leave stop) := by
  have prelude := entry_path c
  obtain ⟨suffix, after⟩ := leave_replay work.exit work.output.resources
  have preserved (j : Fin 104) :
      let p := stop.reg 2#5 + BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.key.savedOffset + j.val)
      stop.mem.cells p = (Crypto.HMACSHA256.RISCV64.enteredFrame .key c.cpu).mem.cells p := by
    dsimp only
    rw [show Crypto.HMACSHA256.RISCV64.HmacRoutine.key.savedOffset = 0 by rfl, Nat.zero_add]
    change stop.mem.cells (stop.reg 2#5 + BitVec.ofNat 64 j.val) =
      (entered c.cpu).mem.cells (stop.reg 2#5 + BitVec.ofNat 64 j.val)
    rw [work.exit.stack]
    apply work.output.saved
    exact caller_region_contains_offset _ (saved_valid c) j.val (by change j.val < 112; have := j.isLt; omega)
  obtain ⟨sp, pc, saved⟩ := epilogue_restores .key c.cpu stop
    (work.exit.stack.trans (enteredFrame_sp .key c.cpu).symm) c.returnAlign preserved
  have status : (returned stop).reg 10#5 = stop.reg 10#5 := by
    apply after.keeps_register
    intro op member
    have good : leave.all (fun x => !(x.target == some 10#5)) = true := by decide +kernel
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp good op member
  have fixed (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) : (returned stop).reg r = stop.reg r := by
    apply after.keeps_register
    intro op member
    have good : ∀ r ∈ ([3#5, 4#5] : List Reg), leave.all (fun x => !(x.target == some r)) = true := by decide +kernel
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp (good r held) op member
  have eq : ∀ i : Fin 13, (frameSlot i.val).register = savedReg i := by decide +kernel
  refine ⟨(prelude.append work.path).append (leave_path work.exit work.output.resources), ?_, status.trans work.status,
    work.output.with_memory (restoredFrame_memory .key stop), pc, sp,
    fun i => by rw [← eq]; exact saved i, fun r hit =>
      (fixed r hit).trans ((work.fixed r hit).trans (entry_fixed _ r hit))⟩
  have lengths (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
      (observations ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons first rest ih => simp only [observations, List.length_cons, ih]
  simp only [List.length_append, lengths]
  have front : enter.length = 18 := by decide +kernel
  have back : leave.length = 15 := by decide +kernel
  have budget := work.budget
  omega

theorem serial_pair {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    ∃ x y events, SerialResult c x events ∧ SerialResult d y events := by
  obtain ⟨a,b,es,left,right⟩ := decoder_pair same (initialized c) (initialized d)
    (progress_start c (entry_path c))
    (progress_start d (entry_path d)) (Nat.zero_le _)
  have l := serial_continue c left
  have r := serial_continue d right
  rw [← entry_matched same,← leave_matched same left.exit right.exit] at r
  exact ⟨_,_,_,l,r⟩

theorem decode_schedule {base : Addr} (c : Invocation base) (env : c.Environment)
    {s : CPU} {events : List (List Access)} (ran : SerialResult c.borrowed s events) :
    ∃ out, SailExecution c env events out ∧ events.length ≤ 2048 * c.n + 36 ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu c.n) (memoryEvent access) := by
  obtain ⟨physical, machine, out, run, agrees, system, same, exactView, frame, allowed⟩ :=
    realize_path c env ran.path
  have reg (r : Reg) : out.reg r = s.reg r := by
    rw [exactView]
    simp only [view, CPU.write, CPU.reg, same.registers]
  have outcome := borrowed_inputs c
  have prefixEq : outputs c.borrowed = outputs c := congrArg writtenPrefix outcome
  have result : Result c out := by
    refine ⟨(reg _).trans (ran.status.trans (congrArg BlobToPoly.status outcome)), ?_, ?_, ?_,
      same.pc.symm.trans ((congrArg CPU.pc exactView).symm.trans ran.returned),
      (reg _).trans ran.stack, fun i => (reg _).trans (ran.saved i), fun r hit => (reg r).trans (ran.fixed r hit)⟩
    · intro i within
      have hi := Nat.lt_of_lt_of_le within (outputs_bounded c)
      have unchanged : readLimbs physical.mem (outputAt c i).base = readLimbs out.mem (outputAt c i).base :=
        read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
          (fun p held => same.memory p (.inr (.inr (value_inside c.outputValid hi p held))))
      rw [← unchanged, ← read_limbs_view (scope base c.cpu c.n),
        ← show s.mem = restrictMem _ physical.mem from congrArg CPU.mem exactView]
      rw [← prefixEq] at within ⊢
      exact ran.output.filled i within
    · intro i hi count p held
      have selected : (scope base c.cpu c.n).exclusive p := .inr (value_inside c.outputValid count p held)
      rw [← prefixEq] at hi
      have kept := ran.output.untouchedOutput i hi count p held
      rw [exactView] at kept
      change (restrictMem _ physical.mem).cells p = (restrictMem _ c.cpu.mem).cells p at kept
      simp only [cells_view_exclusive _ _ _ selected] at kept
      exact (same.memory p (.inr selected)).symm.trans kept
    · intro p held outside
      exact (same.memory p held).symm.trans (frame p outside)
  exact ⟨(out, machine), ⟨run, agrees, system⟩, ran.bounded, result, allowed⟩

#print axioms serial_pair
#print axioms decode_schedule
end Crypto.Kzg.BlobToPoly.RISCV64
