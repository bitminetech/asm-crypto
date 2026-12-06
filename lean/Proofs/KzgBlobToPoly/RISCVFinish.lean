import Proofs.KzgBlobToPoly.RISCVLoop

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (observations fragment_replay)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.Kzg.FrFromDigest.RISCV64 (phase_grants savedReg)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg enteredFrame_sp frameSlot epilogue_restores restoredFrame_memory)

theorem leave_replay {base : Addr} {c : Invocation base} {s : CPU}
    (point : ExitPoint c s) (res : ParserResources c s) :
    ∃ events, Crypto.Poly1305.RISCV64.Replay riscvInstructions base s leave events (returned s) := by
  have grants : SizedWindows 112 [2#5] [] s := by
    refine ⟨?_, by simp⟩
    intro r listed off aligned fits
    have rEq : r = 2#5 := by simpa using listed
    subst r
    rw [point.stack]
    exact read_window s (savedArea c.cpu) (saved_valid c) (saved_aligned c)
      (fun p hit => res.stackRead p (saved_inside c p hit)) off aligned fits
  have loads := phase_grants (ops := loadSlots) grants (by decide +kernel)
  have rights : Crypto.Poly1305.RISCV64.DataGrants leave s := by
    unfold leave
    rw [Crypto.Poly1305.RISCV64.dataGrants_append]
    exact ⟨loads, ⟨rfl, rfl, trivial⟩⟩
  obtain ⟨events, ran⟩ := fragment_replay fragments_checked.2.2.2.2.2.2 point.pc
    (res.loaded .wrapper) (res.code .wrapper) rights
  rw [leave_effect] at ran
  exact ⟨events, ran⟩

theorem leave_path {base : Addr} {c : Invocation base} {s : CPU}
    (point : ExitPoint c s) (res : ParserResources c s) :
    Path base s (observations leave s) (returned s) := by
  obtain ⟨events, ran⟩ := leave_replay point res
  have path := Path.single (base := base) .wrapper ran
  rw [ran.observations_eq] at path
  exact path

private theorem entry_fixed (s : CPU) (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) :
    (entered s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl
  all_goals
    unfold entered copiedArgs
    simp (config := {decide := true}) only [reg_put, reg_advance, if_false]
    exact enteredFrame_reg .key _ _ (by decide)

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU)
    (events : List (List Access)) : Prop where
  path : Path base c.cpu events out
  bounded : events.length ≤ 2048 * c.n + 36
  status : out.reg 10#5 = BlobToPoly.status (inputs c)
  output : Progress c out (outputs c).length
  returned : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem serial {base : Addr} (c : Invocation base) : ∃ out events, SerialResult c out events := by
  have prelude := entry_path c
  obtain ⟨stopped, middle, work⟩ := loop c (initialized c) (progress_start c prelude) (Nat.zero_le _)
  obtain ⟨suffix, after⟩ := leave_replay work.exit work.output.resources
  have preserved (j : Fin 104) :
      let p := stopped.reg 2#5 + BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.key.savedOffset + j.val)
      stopped.mem.cells p = (Crypto.HMACSHA256.RISCV64.enteredFrame .key c.cpu).mem.cells p := by
    dsimp only
    rw [show Crypto.HMACSHA256.RISCV64.HmacRoutine.key.savedOffset = 0 by rfl, Nat.zero_add]
    change stopped.mem.cells (stopped.reg 2#5 + BitVec.ofNat 64 j.val) =
      (entered c.cpu).mem.cells (stopped.reg 2#5 + BitVec.ofNat 64 j.val)
    rw [work.exit.stack]
    apply work.output.saved
    exact caller_region_contains_offset _ (saved_valid c) j.val (by change j.val < 112; have := j.isLt; omega)
  obtain ⟨sp, pc, saved⟩ := epilogue_restores .key c.cpu stopped
    (work.exit.stack.trans (enteredFrame_sp .key c.cpu).symm) c.returnAlign preserved
  have status : (returned stopped).reg 10#5 = stopped.reg 10#5 := by
    apply after.keeps_register
    intro op member
    have good : leave.all (fun x => !(x.target == some 10#5)) = true := by decide +kernel
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp good op member
  have fixed (r : Reg) (held : r ∈ ([3#5, 4#5] : List Reg)) : (returned stopped).reg r = stopped.reg r := by
    apply after.keeps_register
    intro op member
    have good : ∀ r ∈ ([3#5, 4#5] : List Reg), leave.all (fun x => !(x.target == some r)) = true := by decide +kernel
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp (good r held) op member
  have eq : ∀ i : Fin 13, (frameSlot i.val).register = savedReg i := by decide +kernel
  refine ⟨returned stopped, observations enter c.cpu ++ middle ++ suffix,
    (prelude.append work.path).append (Path.single .wrapper after), ?_, status.trans work.status,
    work.output.with_memory (restoredFrame_memory .key stopped), pc, sp,
    fun i => by rw [← eq]; exact saved i, fun r hit =>
      (fixed r hit).trans ((work.fixed r hit).trans (entry_fixed _ r hit))⟩
  have lengths (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
      (observations ops s).length = ops.length := by
    induction ops generalizing s with
    | nil => rfl
    | cons first rest ih => simp only [observations, List.length_cons, ih]
  simp only [List.length_append, lengths, after.event_count]
  have front : enter.length = 18 := by decide +kernel
  have back : leave.length = 15 := by decide +kernel
  have budget := work.budget
  omega

end Crypto.Kzg.BlobToPoly.RISCV64
