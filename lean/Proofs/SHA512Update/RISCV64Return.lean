import Proofs.SHA512Blocks.RISCV64UpdateTail
import Proofs.SHA512Block.RISCV64SeedFinalizeFrame
import Proofs.SHA512OneShot.RISCV64TailCopy
import Proofs.SHA512OneShot.RISCV64UpdateControl
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.Poly1305.RISCV64 (execute callerLeave caller_return_slot caller_return_stack caller_return_pc
  caller_return_memory frameSlotAddress savedOffset align_link)
open Crypto.SHA512Block.RISCV64

def returnReady (s : CPU) := execute seedFinalizeStatus s
def finish (s : CPU) := execute (callerLeave 0) (returnReady s)

structure ReturnPlacement (entry s : CPU) : Prop where
  setup : SegmentAccess seedUpdateStatusImage seedFinalizeStatus s (returnReady s)
  restore : SegmentAccess seedUpdateReturnImage (callerLeave 0) (returnReady s) (finish s)
  stack : s.reg 2#5 = entry.reg 2#5 - 112#64
  even : (entry.reg 1#5).toNat % 2 = 0
  words : ∀ i : Fin 13, s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
    entry.reg (frameSlot i.val).register

structure ReturnResult (entry s out : CPU) : Prop where
  pc : out.pc = entry.reg 1#5
  stack : out.reg 2#5 = entry.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = entry.reg (frameSlot i.val).register
  memory : out.mem = s.mem

theorem return_exact {scope : BorrowScope} {entry s : CPU} (g : ReturnPlacement entry s) :
    ScopedPolyPhase scope s (finish s) ∧ ReturnResult entry s (finish s) := by
  let a := returnReady s
  have one := ScopedPolyPhase.segment (scope := scope) g.setup
    status_checked.1 status_checked.2 seedUpdateStatus_decode
  have two := ScopedPolyPhase.segment (scope := scope) g.restore
    tail_checked.1 tail_checked.2 seedUpdateTail_decode
  have stat := seedFinalizeStatus_effect s
  have sp : a.reg 2#5 = s.reg 2#5 := stat.2.1
  have ram : a.mem = s.mem := stat.2.2.1
  have slot (i : Fin 13) : a.mem.read64 (frameSlotAddress 0 a (frameSlot i.val)) =
      entry.reg (frameSlot i.val).register := by
    unfold frameSlotAddress savedOffset
    rw [sp, ram, frameSlot_index i, Nat.zero_add]
    exact g.words i
  have link : a.mem.read64 (a.reg 2#5 + BitVec.ofNat 64 0) = entry.reg 1#5 := by
    rw [ram, sp]
    exact g.words ⟨0, by decide⟩
  refine ⟨one.trans two, ?_, ?_, (callerLeave_keeps_status a 0).trans stat.1, ?_,
    (caller_return_memory 0 a).trans ram⟩
  · exact (caller_return_pc 0 a).trans ((congrArg (· &&& ~~~(1#64)) link).trans (align_link _ g.even))
  · rw [show (finish s).reg 2#5 = _ from caller_return_stack 0 a, sp, g.stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    exact (caller_return_slot 0 a _ member).trans (slot i)

open Crypto.SHA512Blocks.RISCV64.Caller (tailStart tailEnd tailReturned UpdateTailPlacement)
open Crypto.SHA512OneShot.RISCV64 (tailCopySetup_effect runTailCopy_result)

private theorem tail_poly {scope : BorrowScope} {s : CPU} {n : Nat}
    (plan : UpdateTailPlacement s n) : ScopedPolyPhase scope s (tailEnd s n) := by
  let start := tailStart s
  have args := ScopedPolyPhase.segment (scope := scope) plan.setup
    copySetup_checked.1 copySetup_checked.2 copySetup_decode
  have atIndex (j : Nat) (bound : j ≤ n) : ScopedPolyPhase scope start (runSeedCopy start j) := by
    induction j with
    | zero => exact .refl scope _
    | succ j ih =>
      have step1 := ScopedPolyPhase.segment (scope := scope) (plan.guard j (by omega))
        copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
      have step2 := ScopedPolyPhase.segment (scope := scope) (plan.move j (by omega))
        (by decide +kernel) (by decide +kernel) copyMove_decode
      rw [move_then_jump] at step2
      exact (ih (by omega)).trans (step1.trans step2)
  have stop := ScopedPolyPhase.segment (scope := scope) (plan.guard n (Nat.le_refl n))
    copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode
  exact args.trans ((atIndex n (Nat.le_refl n)).trans stop)

theorem tail_returns {scope : BorrowScope} {entry s : CPU} {n : Nat}
    (plan : UpdateTailPlacement s n) (fit : n ≤ 127)
    (count : (tailStart s).reg 6#5 = BitVec.ofNat 64 n)
    (apart : ∀ i < n, n ≤ ((tailStart s).reg 9#5 + BitVec.ofNat 64 i - (tailStart s).reg 7#5).toNat)
    (stack : (tailEnd s n).reg 2#5 = entry.reg 2#5 - 112#64)
    (even : (entry.reg 1#5).toNat % 2 = 0)
    (save : ∀ i : Fin 13, (tailEnd s n).mem.read64 ((tailEnd s n).reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      entry.reg (frameSlot i.val).register) :
    let out := tailReturned s n
    ScopedPolyPhase scope s out ∧ ReturnResult entry (tailEnd s n) out ∧
      (∀ i : Fin n, out.mem.read8 (s.reg 8#5 + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (s.reg 8#5 + 72#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  have body := runTailCopy_result (tailStart s) n (by omega) count apart n (Nat.le_refl n)
  have prep := tailCopySetup_effect s
  have dst : (tailStart s).reg 7#5 = s.reg 8#5 + 72#64 := prep.destination
  have src : (tailStart s).reg 9#5 = s.reg 9#5 := prep.source
  have mem : (tailStart s).mem = s.mem := prep.memory
  have guard : (tailEnd s n).mem = (runSeedCopy (tailStart s) n).mem := by
    unfold tailEnd
    change (seedCopyGuard.step (runSeedCopy (tailStart s) n)).mem = _
    unfold seedCopyGuard
    change ((if _ then _ else _) : CPU).mem = _
    split <;> rfl
  have atEnd : ReturnPlacement entry (tailEnd s n) := ⟨plan.status, plan.restore, stack, even, save⟩
  obtain ⟨exitPath, exit⟩ := return_exact (scope := scope) atEnd
  refine ⟨(tail_poly plan).trans exitPath, exit, ?_, ?_⟩
  · intro i
    have byte := body.copied i.val i.isLt
    rw [dst, src, mem] at byte
    exact (congrArg (fun m : Arm64.Memory => m.read8 _) (exit.memory.trans guard)).trans byte
  · intro p outside
    have same := body.outside p
    rw [dst, mem] at same
    exact (congrArg (fun m : Arm64.Memory => m.cells p) (exit.memory.trans guard)).trans (same outside)

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed
  borrowedSegment_matchedPublic_count scalarReturn_observedPublic)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

theorem return_matched {a b : BorrowScope} {entryS entryT s t : CPU}
    (ls : ReturnPlacement entryS s) (lt : ReturnPlacement entryT t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (finish s) ∧ BorrowedSailTrace b.protected t es (finish t) ∧ es.length ≤ 32 := by
  let known := (publicPath seedFinalizeStatus [0, 2]).getD []
  have shape : (callerLeave 0).dropLast ++ [scalar .ret 2] = callerLeave 0 := by decide +kernel
  have flow : publicPath seedFinalizeStatus [0, 2] = some known := by decide +kernel
  have subset : ∀ r, r ∈ ([0, 2] : List Crypto.RISCV64.Reg) → r ∈ known := by decide +kernel
  obtain ⟨_, fs, ft, after, statusCost⟩ := borrowedSegment_matchedPublic_count ls.setup lt.setup rs rt
    status_checked.1 status_checked.2 seedUpdateStatus_decode flow same
  have knownExit : PublicFlow [0, 2] (returnReady s) (returnReady t) :=
    ⟨after.pc, fun r h => after.regs r (subset r h)⟩
  have seen := scalarReturn_observedPublic knownExit
    (show (publicPath (callerLeave 0).dropLast [0, 2]).isSome = true by decide +kernel)
  rw [shape] at seen
  have left := borrowedSegment_observed ls.restore tail_checked.1 tail_checked.2
    seedUpdateTail_decode (rs.preserved fs.permissions)
  have right := borrowedSegment_observed lt.restore tail_checked.1 tail_checked.2
    seedUpdateTail_decode (rt.preserved ft.permissions)
  refine ⟨_, fs.append left, ft.append (seen.symm ▸ right), ?_⟩
  rw [List.length_append, statusCost, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
  decide +kernel

end Crypto.SHA512Update.RISCV64
