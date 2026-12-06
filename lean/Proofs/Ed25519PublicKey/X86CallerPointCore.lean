import Proofs.Ed25519PublicKey.X86CallerPointLink

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation DataArg)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem coreLinkOffset (op : PointOperation) (s : Cpu) (j : Fin 8) :
    pointLinkByte s j = callerStack s (pointOwnFrame op) + BitVec.ofNat 64 (pointCoreFrameBytes op + j.val) := by
  unfold pointLinkByte callerStack
  have extent : 48#64 + pointOwnFrame op = BitVec.ofNat 64 (pointCoreFrameBytes op) := by cases op <;> rfl
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_sub, extent, BitVec.sub_add_cancel]

private theorem coreLinkFieldAway {op base auth original s}
    (fixed : s.regs.get .rsp = callerStack original (pointOwnFrame op))
    (window : PointFieldWindows op base auth s)
    (a : DataArg) (fit : slotFits op a) (j : Fin 8) :
    32 ≤ (pointLinkByte original j - fieldArgument a s).toNat := by
  rw [coreLinkOffset, ← fixed]
  have hj := j.isLt
  cases a with
  | stack offset =>
    change offset + 32 ≤ coreLocalBytes op at fit
    change 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (pointCoreFrameBytes op + j.val) -
      (s.regs.get .rsp + BitVec.ofNat 64 offset)).toNat
    cases op
    · exact slotGap _ (632 + j.val) offset (by omega) (by change offset + 32 ≤ 584 at fit; omega)
        32 (by decide) (Or.inr (by change offset + 32 ≤ 584 at fit; omega))
    · exact slotGap _ (440 + j.val) offset (by omega) (by change offset + 32 ≤ 392 at fit; omega)
        32 (by decide) (Or.inr (by change offset + 32 ≤ 392 at fit; omega))
  | result offset =>
    change offset + 32 ≤ 128 at fit
    change 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (pointCoreFrameBytes op + j.val) -
      (s.regs.get .rbx + BitVec.ofNat 64 offset)).toNat
    rw [window.output, BitVec.add_assoc]
    cases op
    · change 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (632 + j.val) -
        (s.regs.get .rsp + (BitVec.ofNat 64 768 + BitVec.ofNat 64 offset))).toNat
      rw [← BitVec.ofNat_add]
      exact slotGap _ (632 + j.val) (768 + offset) (by omega) (by omega) 32 (by decide) (Or.inl (by omega))
    · change 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (440 + j.val) -
        (s.regs.get .rsp + (BitVec.ofNat 64 448 + BitVec.ofNat 64 offset))).toNat
      rw [← BitVec.ofNat_add]
      exact slotGap _ (440 + j.val) (448 + offset) (by omega) (by omega) 32 (by decide) (Or.inl (by omega))

private theorem coreLinkScratchAway (op : PointOperation) (s t : Cpu) (j : Fin 8) (n : Nat) (small : n ≤ 80)
    (fixed : t.regs.get .rsp = callerStack s (pointOwnFrame op)) :
    n ≤ (pointLinkByte s j - (t.regs.get .rsp - BitVec.ofNat 64 n)).toNat := by
  have away : n ≤ (BitVec.ofNat 64 (pointCoreFrameBytes op + j.val + n)).toNat := by
    have hj := j.isLt
    have cap : pointCoreFrameBytes op ≤ 632 := by cases op <;> decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [coreLinkOffset op s j, ← fixed]
  have delta : t.regs.get .rsp + BitVec.ofNat 64 (pointCoreFrameBytes op + j.val) -
      (t.regs.get .rsp - BitVec.ofNat 64 n) = BitVec.ofNat 64 (pointCoreFrameBytes op + j.val + n) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    simp only [BitVec.ofNat_add]
    calc
      t.regs.get .rsp + (BitVec.ofNat 64 (pointCoreFrameBytes op) + BitVec.ofNat 64 j.val) =
        ((t.regs.get .rsp - BitVec.ofNat 64 n) + BitVec.ofNat 64 n) +
          (BitVec.ofNat 64 (pointCoreFrameBytes op) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [delta]
  exact away

structure PointCoreCallerRun (windows : Bool) (root : Val) (auth : Authority) (op : PointOperation) (s : Cpu) : Prop where
  placement : PointCorePlacement op (imageBase windows root (pointRoutine op)) auth s
  operands : PointDataPlacement op s
  trace : LinkedPath windows root auth s (pointReturned op s)
  live : (pointWorked op s).ms = none
  link : PointReturnCanonical op s
  stack : (pointReturned op s).regs.get .rsp = s.regs.get .rsp + 8#64
  pc : (pointReturned op s).rip = s.mem.readSize .q (s.regs.get .rsp)
  returnedLive : (pointReturned op s).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerPointCore_fromMemory {windows root auth op s}
    (entry : PointCoreEntryMemory op (imageBase windows root (pointRoutine op)) auth s)
    (frame : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth (pointOperands op s))
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (restore : ∀ j < 56, canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j)) :
    PointCoreCallerRun windows root auth op s := by
  let n := (pointCallList op).length
  let initial := pointOperands op s
  let finished := pointWorked op s
  let setup := pointCoreEntry_fromMemory entry
  obtain ⟨after, fields, places⟩ := callerPointFieldSequence frame setup.pc setup.live n (by rfl)
  have preserved (j : Fin 8) := callerPointFieldSequence_frame frame setup.pc setup.live n (by rfl)
    (pointLinkByte s j) (fun i => coreLinkFieldAway setup.stack frame _ (pointCallSlots op i).1 j)
    (coreLinkScratchAway op s initial j 8 (by decide) setup.stack)
    ((show 64 ≤ 80 from by decide).trans (coreLinkScratchAway op s initial j 80 (by decide) setup.stack))
  have sp : finished.regs.get .rsp + pointOwnFrame op = s.regs.get .rsp - 48#64 := by
    rw [show finished.regs.get .rsp = _ from (preserved ⟨0, by decide⟩).1, setup.stack, callerStack,
      BitVec.sub_add_cancel]
  have word : finished.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [byteView_read64, byteView_read64]
    exact read64_eq_of_cells _ (fun j => (preserved j).2.2.trans (pointOperands_keepsLink op s entry.live j))
  have target : PointReturnCanonical op s := by
    change canonical (finished.mem.readSize .q (finished.regs.get .rsp + pointOwnFrame op + 48#64)) = true
    rw [sp, BitVec.sub_add_cancel, word]
    exact link
  have pos : finished.rip = imageBase windows root (pointRoutine op) + BitVec.ofNat 64 (pointCoreReturnPC op) := by
    have h := after.pc
    rw [pointFieldStagePC, dif_neg (by omega : ¬ n < (pointCallList op).length)] at h
    exact h
  have epilogue := callerPointCoreReturn (s := finished) ⟨after.memory.linked.text, entry.code, pos, after.live, target,
    fun j fit => by rw [sp]; exact restore j fit⟩
  have all : PointCorePlacement op (imageBase windows root (pointRoutine op)) auth s :=
    ⟨setup.entry, fun i => (places i i.isLt).1, epilogue⟩
  have data : PointDataPlacement op s := ⟨fun i => (places i i.isLt).2⟩
  have enterPath : LinkedPath windows root auth s initial := by
    obtain ⟨events, trace, _, _⟩ := pointEntry_linkedTracePublic (windows := windows) (base := root) op setup.entry setup.entry rfl rfl rfl rfl (fun _ => rfl) entry.live entry.live
    exact ⟨events, trace⟩
  have returnPath : LinkedPath windows root auth finished (pointReturned op s) :=
    ⟨_, LinkedReplay.fromScalar (pointFetch windows root op) (scalarAccessTrace epilogue)⟩
  have finalState := Crypto.HMACSHA256.X86_64.return_run finished (pointOwnFrame op) 7 after.live target
  have pcReturn : (pointReturned op s).rip = s.mem.readSize .q (s.regs.get .rsp) := by
    unfold pointReturned pointReturnCode
    rw [finalState, (Crypto.HMACSHA256.X86_64.restored_stack_and_link _ _ _).2.1, sp,
      BitVec.sub_add_cancel, word]
  have returned : (pointReturned op s).ms = none := by
    unfold pointReturned pointReturnCode
    rw [finalState, Crypto.HMACSHA256.X86_64.restored_live]
    exact after.live
  exact ⟨all, data, enterPath.trans (fields.trans returnPath), after.live, target,
    pointCore_returnStack all data entry.live after.live target, pcReturn, returned⟩

end Crypto.Ed25519.PublicKey.X86_64
