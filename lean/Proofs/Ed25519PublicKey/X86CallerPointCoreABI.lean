import Proofs.Ed25519PublicKey.X86CallerPointCore

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset return_run restored_register frame_saved_word frame_saved_memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64 savedReg)

private theorem coreSavedDelta (op : PointOperation) (s : Cpu) :
    savedBase s = callerStack s (pointOwnFrame op) + pointOwnFrame op := by
  rw [callerStack, savedBase, BitVec.sub_add_cancel]

private theorem coreSavedFieldAway {op base auth original s}
    (fixed : s.regs.get .rsp = callerStack original (pointOwnFrame op))
    (window : PointFieldWindows op base auth s)
    (a : DataArg) (fit : slotFits op a) (j : Fin 56) :
    32 ≤ (savedBase original + BitVec.ofNat 64 j.val - fieldArgument a s).toNat := by
  rw [coreSavedDelta, ← fixed, BitVec.add_assoc]
  have hj := j.isLt
  cases a with
  | stack offset =>
    change offset + 32 ≤ coreLocalBytes op at fit
    unfold fieldArgument
    cases op
    · change 32 ≤ (s.regs.get .rsp + (BitVec.ofNat 64 584 + BitVec.ofNat 64 j.val) -
        (s.regs.get .rsp + BitVec.ofNat 64 offset)).toNat
      rw [← BitVec.ofNat_add]
      change offset + 32 ≤ 584 at fit
      exact slotGap _ (584 + j.val) offset (by omega) (by omega) 32 (by decide) (Or.inr (by omega))
    · change 32 ≤ (s.regs.get .rsp + (BitVec.ofNat 64 392 + BitVec.ofNat 64 j.val) -
        (s.regs.get .rsp + BitVec.ofNat 64 offset)).toNat
      rw [← BitVec.ofNat_add]
      change offset + 32 ≤ 392 at fit
      exact slotGap _ (392 + j.val) offset (by omega) (by omega) 32 (by decide) (Or.inr (by omega))
  | result offset =>
    change offset + 32 ≤ 128 at fit
    change 32 ≤ (s.regs.get .rsp + (pointOwnFrame op + BitVec.ofNat 64 j.val) -
      (s.regs.get .rbx + BitVec.ofNat 64 offset)).toNat
    rw [window.output, BitVec.add_assoc]
    cases op
    · change 32 ≤ (s.regs.get .rsp + (BitVec.ofNat 64 584 + BitVec.ofNat 64 j.val) -
        (s.regs.get .rsp + (BitVec.ofNat 64 768 + BitVec.ofNat 64 offset))).toNat
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact slotGap _ (584 + j.val) (768 + offset) (by omega) (by omega) 32 (by decide) (Or.inl (by omega))
    · change 32 ≤ (s.regs.get .rsp + (BitVec.ofNat 64 392 + BitVec.ofNat 64 j.val) -
        (s.regs.get .rsp + (BitVec.ofNat 64 448 + BitVec.ofNat 64 offset))).toNat
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact slotGap _ (392 + j.val) (448 + offset) (by omega) (by omega) 32 (by decide) (Or.inl (by omega))

private theorem coreSavedScratchAway (op : PointOperation) (s t : Cpu) (j : Fin 56) (n : Nat) (small : n ≤ 80)
    (fixed : t.regs.get .rsp = callerStack s (pointOwnFrame op)) :
    n ≤ (savedBase s + BitVec.ofNat 64 j.val - (t.regs.get .rsp - BitVec.ofNat 64 n)).toNat := by
  rw [coreSavedDelta, ← fixed]
  have move : t.regs.get .rsp + pointOwnFrame op + BitVec.ofNat 64 j.val -
      (t.regs.get .rsp - BitVec.ofNat 64 n) = pointOwnFrame op + BitVec.ofNat 64 j.val + BitVec.ofNat 64 n := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      t.regs.get .rsp + pointOwnFrame op + BitVec.ofNat 64 j.val =
        ((t.regs.get .rsp - BitVec.ofNat 64 n) + BitVec.ofNat 64 n) + pointOwnFrame op + BitVec.ofNat 64 j.val := by
        rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [move]
  have hj := j.isLt
  cases op
  · change n ≤ (BitVec.ofNat 64 584 + BitVec.ofNat 64 j.val + BitVec.ofNat 64 n).toNat
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · change n ≤ (BitVec.ofNat 64 392 + BitVec.ofNat 64 j.val + BitVec.ofNat 64 n).toNat
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem callerPointCore_restores {windows root auth op s}
    (entry : PointCoreEntryMemory op (imageBase windows root (pointRoutine op)) auth s)
    (frame : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth (pointOperands op s))
    (core : PointCoreCallerRun windows root auth op s)
    (i : Fin 6) : (pointReturned op s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let cursor := pointOperands op s
  let n := (pointCallList op).length
  let setup := pointCoreEntry_fromMemory entry
  have preserved (j : Fin 56) := callerPointFieldSequence_frame frame setup.pc setup.live n (by rfl)
    (savedBase s + BitVec.ofNat 64 j.val)
    (fun i => coreSavedFieldAway setup.stack frame _ (pointCallSlots op i).1 j)
    (coreSavedScratchAway op s cursor j 8 (by decide) setup.stack)
    ((show 64 ≤ 80 from by decide).trans (coreSavedScratchAway op s cursor j 80 (by decide) setup.stack))
  have area : (pointWorked op s).regs.get .rsp + pointOwnFrame op = savedBase s := by
    rw [show (pointWorked op s).regs.get .rsp = _ from (preserved ⟨0, by decide⟩).1, setup.stack, ← coreSavedDelta]
  have words : (pointWorked op s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pointSaved op s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro k
    let index : Fin 56 := ⟨savedOffset i + k.val, by
      have hi := i.isLt
      have hk := k.isLt
      unfold savedOffset
      omega⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (preserved index).2.2.trans (pointOperands_keepsSaved op s entry.live index)
  have saved : (pointSaved op s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem := by
    rw [show pointSaved op s = enteredCaller s (pointOwnFrame op) 7 from
      caller_enter_execution s (pointOwnFrame op) 7 entry.live,
      show (enteredCaller s (pointOwnFrame op) 7).mem = _ from (entered_caller_state s (pointOwnFrame op) 7).2.2.2,
      frame_saved_memory]
  unfold pointReturned pointReturnCode
  rw [return_run _ _ _ core.live core.link, restored_register, area]
  change _ = s.regs.get (savedReg i)
  exact words.trans ((congrArg (fun m => m.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))) saved).trans
    (frame_saved_word .entry s i))

end Crypto.Ed25519.PublicKey.X86_64
