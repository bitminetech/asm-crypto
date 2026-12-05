import Proofs.KzgFrInverse.ARMInitializedGrants

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64
  (frameMem read64_eq_of_cells savedRegister writeWords_canRead writeWords_outside writeWords_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Cryptography.Bls (Fr)

namespace PowerInputs

variable {base : Word} {s : State}

theorem arithmetic (a : PowerInputs base s) : BodyResult base s (afterRounds s) :=
  initialized_body a.initialization a.pc a.live a.power a.iteration_grants a.canonical a.copied

theorem output_grant {e : ExponentWords} {value : Nat} (a : PowerInputs base s e) {t : State} (body : BodyResult base s t e value) : OutputArea t := by
  have acc : (⟨t.sp, 32⟩ : Region) = localAcc s := by
    change (⟨t.sp, 32⟩ : Region) = ⟨(localAcc s).base, 32⟩
    rw [body.locals, local_acc_base]
  have target : (⟨t.readReg64 .x19, 32⟩ : Region) = outputArea s :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) body.destination
  obtain ⟨_, walk⟩ := body.path
  refine ⟨acc.symm ▸ a.acc_valid, target.symm ▸ a.output, ?_, ?_⟩
  · rw [acc, target]
    exact a.disjoint a.stackOutput 0 32 (by decide)
  · rw [body.destination]
    apply write_block t.mem (outputArea s) a.output _ (by change 32 ≤ 32; decide)
    intro p member
    have granted := a.outputWrite p member
    change t.mem.allPerm (fun q => q.w && !q.x) p 1 = true
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    rw [walk.keeps_permissions]
    exact (allPerm_true_iff _ _ _ _).mp granted j fit

private theorem saved_word_address (s : State) (i : Fin 12) (j : Fin 8) :
    (s.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      powerLocals s + BitVec.ofNat 64 (64 + 8 * i.val + j.val) := by
  have start : s.sp - 96#64 = powerLocals s + 64#64 := local_save_base s |>.symm
  simp only [start, BitVec.ofNat_add, BitVec.add_assoc]

theorem saved_cell {e : ExponentWords} {value : Nat} (a : PowerInputs base s e) {t : State} (body : BodyResult base s t e value)
    (i : Fin 12) (j : Fin 8) :
    (copiedResult t).mem.cells ((s.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
      (frameMem s 96).cells ((s.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  let p := (s.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have position : p = powerLocals s + BitVec.ofNat 64 (64 + 8 * i.val + j.val) := saved_word_address s i j
  have bound : 64 + 8 * i.val + j.val < 160 := by have := i.isLt; have := j.isLt; omega
  have inside : (localArea s).Contains p := by
    rw [position]
    exact caller_region_contains_offset _ a.stack _ bound
  have outside : ¬(outputArea s).Contains p := fun h => a.stackOutput _ ⟨inside, h⟩
  have notOutput : 32 ≤ (p - s.readReg64 .x0).toNat := caller_outside_delta _ a.output _ outside
  have below : 32 ≤ (p - powerLocals s).toNat := by
    rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have copied : 32 ≤ (p - (powerLocals s + 32#64)).toNat := by
    rw [position, show (64 + 8 * i.val + j.val : Nat) = 32 + (32 + 8 * i.val + j.val) by omega,
      BitVec.ofNat_add, ← BitVec.add_assoc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have memory := (output_copy body.returnGrants (a.output_grant body)).1
  change (copiedResult t).mem.cells p = (frameMem s 96).cells p
  rw [memory, body.destination, writeLimbs, writeWords_outside _ _ _ _ _ notOutput, body.frame p below,
    (after_input s a.before_copy).mem, writeLimbs, writeWords_outside _ _ _ _ _ copied]

theorem restore_grants {e : ExponentWords} {value : Nat} (a : PowerInputs base s e) {t : State} (body : BodyResult base s t e value) :
    Restoration s (released (copiedResult t)) := by
  have output := output_copy body.returnGrants (a.output_grant body)
  have stack : (released (copiedResult t)).sp = s.sp - 96#64 := by
    change (copiedResult t).sp + 64#64 = _
    rw [output.2.1, body.locals]
    exact local_save_base s
  refine ⟨stack, ?_, ?_, ?_⟩
  · unfold State.spAligned
    rw [stack, a.savedAligned]
    rfl
  · intro i
    rw [stack]
    change (copiedResult t).mem.canRead _ _ = true
    rw [canRead_cells_eq (copiedResult t).mem (frameMem s 96) _ _
      (fun j fit => a.saved_cell body i ⟨j, fit⟩)]
    apply writeWords_canRead
    rw [← local_save_base]
    exact caller_region_read _ _ a.saved_valid (fun p h =>
      a.stackRead p (subregion_member a.stack (by change 160 ≤ 160; decide) h)) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [stack]
    change (copiedResult t).mem.read64 _ = _
    have saved := read64_eq_of_cells ((s.sp - 96#64) + BitVec.ofNat 64 (8 * i.val)) (a.saved_cell body i)
    exact saved.trans (writeWords_word s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) 12
      i.val i.isLt (by decide))

end PowerInputs

def powerResult (s : State) : State := finishedPower (afterRounds s)

structure PowerResult (base : Word) (s out : State) (wanted : Nat := inverseAnswer s) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events out
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  status : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(localArea s).Contains p → ¬(outputArea s).Contains p → out.mem.cells p = s.mem.cells p
  value : (readLimbs out.mem (s.readReg64 .x0)).value = wanted

attribute [local irreducible] afterInput

private theorem power_frame {base : Word} {s t : State} {e : ExponentWords} {value : Nat}
    (a : PowerInputs base s e)
    (body : BodyResult base s t e value) (m : Arm64.Memory)
    (mem : m = writeLimbs t.mem (s.readReg64 .x0) (readLimbs t.mem t.sp)) :
    ∀ p, ¬(localArea s).Contains p → ¬(outputArea s).Contains p → m.cells p = s.mem.cells p := by
  intro p outside avoids
  have afterWrite : 32 ≤ (p - s.readReg64 .x0).toNat :=
    caller_outside_delta _ a.output p avoids
  have afterAcc : 32 ≤ (p - powerLocals s).toNat := by
    have small : ¬(localAcc s).Contains p := fun h => outside (subregion_member a.stack (by change 32 ≤ 160; decide) h)
    have n := caller_outside_delta _ a.acc_valid p small
    change 32 ≤ (p - (localAcc s).base).toNat at n
    simpa only [local_acc_base] using n
  have afterCopy : 32 ≤ (p - (powerLocals s + 32#64)).toNat := by
    have small : ¬(localCopy s).Contains p := fun h => outside (subregion_member a.stack (by change 64 ≤ 160; decide) h)
    exact caller_outside_delta _ a.copy_valid p small
  have afterSave : 8 * 12 ≤ (p - (s.sp - 96#64)).toNat := by
    have small : ¬(localSave s).Contains p := fun h => outside (subregion_member a.stack (by change 160 ≤ 160; decide) h)
    have n := caller_outside_delta _ a.saved_valid p small
    change 96 ≤ (p - (localSave s).base).toNat at n
    simpa only [local_save_base] using n
  have copyFrame : (afterInput s).mem.cells p = (frameMem s 96).cells p :=
    (congrArg (fun mm : Arm64.Memory => mm.cells p) (after_input s a.before_copy).mem).trans
      (writeWords_outside _ _ _ 4 p afterCopy)
  have saveFrame : (frameMem s 96).cells p = s.mem.cells p :=
    writeWords_outside _ _ _ 12 p afterSave
  have outputFrame : m.cells p = t.mem.cells p :=
    (congrArg (fun mm : Arm64.Memory => mm.cells p) mem).trans (writeWords_outside _ _ _ 4 p afterWrite)
  exact outputFrame.trans ((body.frame p afterAcc).trans (copyFrame.trans saveFrame))

private theorem power_value {base : Word} {s t : State} {e : ExponentWords} {value : Nat}
    (body : BodyResult base s t e value)
    (m : Arm64.Memory) (mem : m = writeLimbs t.mem (s.readReg64 .x0) (readLimbs t.mem t.sp)) :
    (readLimbs m (s.readReg64 .x0)).value = value := by
  rw [mem, written_limbs]
  exact body.result

attribute [local irreducible] afterRounds finishedPower

theorem finish_power {base : Word} {s t : State} {e : ExponentWords} {value : Nat}
    (a : PowerInputs base s e) (body : BodyResult base s t e value) : PowerResult base s (finishedPower t) value := by
  obtain ⟨aEvents, aPath⟩ := body.path
  obtain ⟨⟨bEvents, bPath⟩, mem, sp, pc, status, keep⟩ :=
    return_path_effect body (a.output_grant body) (a.restore_grants body)
  exact ⟨⟨aEvents ++ bEvents, aPath.append bPath⟩, pc, sp, status, keep, power_frame a body _ mem,
    power_value body _ mem⟩

theorem run_power {base : Word} {s : State} (a : PowerInputs base s) : PowerResult base s (powerResult s) :=
  finish_power a a.arithmetic

end Crypto.Kzg.FrInverse.ARM64
