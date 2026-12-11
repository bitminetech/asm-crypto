import Proofs.BlsFp12Conjugate.RISCVSerial
import Proofs.BlsFp6NegStandard.RISCVRun

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

set_option maxRecDepth 18000

def copyData := copyLoop.take 2
def copyControl := copyLoop.drop 2

theorem copy_parts : copyLoop = copyData ++ copyControl := by decide +kernel

theorem copy_checks :
    checkFragment riscvInstructions 40 copyData = true ∧
    checkFragment riscvInstructions 48 copyControl = true ∧
    sizedPhaseChecked 8 [29] [30] copyData = true ∧
    sizedPhaseChecked 112 [] [] copyControl = true := by decide +kernel

theorem wrapper_accesses :
    sizedPhaseChecked 112 [] [] allocate = true ∧
    sizedPhaseChecked 112 [] [2] saveAndPrepare = true ∧
    sizedPhaseChecked 112 [] [] highArgs = true ∧
    sizedPhaseChecked 112 [] [] [call] = true ∧
    sizedPhaseChecked 112 [2] [] restoreSlots = true ∧
    sizedPhaseChecked 112 [] [] finish = true := by decide +kernel

private theorem stack_writes {s curr : CPU} (permitted : Permissions s curr)
    (pointer : curr.reg 2#5 = savedBase s) : SizedWindows 112 [] [2] curr := by
  refine ⟨by simp, ?_⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [pointer, ← outer_addr, show (outerFrame s).base = (stack s).base + 224#64 from rfl,
    BitVec.add_assoc, ← show BitVec.ofNat 64 224 = 224#64 from rfl, ← BitVec.ofNat_add]
  exact permitted.stackWrite _ (by omega) (by change 224 + off + 8 ≤ 336; omega)

private theorem stack_reads {s curr : CPU} (permitted : Permissions s curr)
    (pointer : curr.reg 2#5 = savedBase s) : SizedWindows 112 [2] [] curr := by
  refine ⟨?_, by simp⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [pointer, ← outer_addr, show (outerFrame s).base = (stack s).base + 224#64 from rfl,
    BitVec.add_assoc, ← show BitVec.ofNat 64 224 = 224#64 from rfl, ← BitVec.ofNat_add]
  exact permitted.stackRead _ (by omega) (by change 224 + off + 8 ≤ 336; omega)

private theorem start_path (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations prepare s) (entered s) := by
  let allocated := runDecoded allocate s
  have atEntry : s.pc = Image.addr s .wrapper + BitVec.ofNat 64 0 := by simp [Image.addr]
  have reserve := Path.one placed .wrapper checked_fragments.1 atEntry (no_windows wrapper_accesses.1)
  obtain ⟨pc, sp⟩ := Crypto.BlsFp2NegStandard.RISCV64.after_allocate s
  have atSpill : allocated.pc = Image.addr s .wrapper + BitVec.ofNat 64 2 := pc
  have spill := Path.one (reserve.keeps_placed placed) .wrapper checked_fragments.2.1 atSpill
    (sized_phase_grants (stack_writes (reserve.keeps_permissions allowed) sp) wrapper_accesses.2.1)
  unfold entered
  rw [show prepare = allocate ++ saveAndPrepare by decide +kernel, observations_append, run_append]
  exact reserve.append spill

def loopObservations (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopObservations s n ++ observations copyLoop (runCopy s n)

theorem copy_effect (s : CPU) (b : Boundary s) (p : Entered s) (n : Nat) (fits : n ≤ 36) :
    CopyEffect (entered s) (runCopy (entered s) n) n := by
  apply copy_prefix_effect _ p.count (p.target ▸ low_valid b.outputValid) (p.source ▸ low_valid b.sourceValid) _ n fits
  rw [p.target, p.source]
  exact (Or.inr b.separate).imp_right (fun sep addr hit => sep addr ⟨held_low hit.1, held_low hit.2⟩)

private theorem copy_path (s : CPU) (b : Boundary s) (p : Entered s)
    (placed : Placed s (entered s)) (allowed : Permissions s (entered s)) (n : Nat) (fits : n ≤ 36) :
    Path s (entered s) (loopObservations (entered s) n) (runCopy (entered s) n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have previous := ih (by omega)
    let curr := runCopy (entered s) n
    have run := copy_effect s b p n (by omega)
    have rights := previous.keeps_permissions allowed
    have atLoop : curr.pc = s.pc + 40#64 := by
      rw [show curr.pc = _ from run.pc, if_neg (by omega : n ≠ 36), p.pc]
    have span : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member off aligned room
        have reg : r = 29#5 := by simpa using member
        subst r
        have cursor : curr.reg 29#5 = input s + BitVec.ofNat 64 (8*n) := run.src.trans (congrArg (· + _) p.source)
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact rights.left _ (by omega) (by change 8*n+off+8 ≤ 576; omega)
      · intro r member off aligned room
        have reg : r = 30#5 := by simpa using member
        subst r
        have cursor : curr.reg 30#5 = output s + BitVec.ofNat 64 (8*n) := run.dst.trans (congrArg (· + _) p.target)
        rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact rights.result _ (by omega) (by change 8*n+off+8 ≤ 576; omega)
    have atCopy := previous.keeps_placed placed
    have transfer := Path.one atCopy .wrapper copy_checks.1 atLoop
      (sized_phase_grants span copy_checks.2.2.1)
    have atControl : (runDecoded copyData curr).pc = s.pc + 48#64 := by
      rw [linear_run_pc copyData curr (by decide +kernel), atLoop, BitVec.add_assoc]
      rfl
    have control := Path.one (transfer.keeps_placed atCopy) .wrapper copy_checks.2.1 atControl
      (no_windows copy_checks.2.2.2)
    have single := transfer.append control
    change Path s (entered s)
      (loopObservations (entered s) n ++ observations copyLoop curr) (runDecoded copyLoop curr)
    rw [copy_parts, observations_append, run_append]
    exact previous.append single

private theorem callee_permissions (s : CPU) (ready : CalleeReady s) (allowed : Permissions s (child s)) :
    Crypto.BlsFp6NegStandard.RISCV64.Permissions (child s) (child s) := by
  constructor
  · rw [ready.source]
    intro off align fit
    change (Access.read (input s + 288#64 + BitVec.ofNat 64 off) .double).permitted _ = true
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 288 = 288#64 from rfl, ← BitVec.ofNat_add]
    exact allowed.left _ (by omega) (by change off+8 ≤ 288 at fit; change 288+off+8 ≤ 576; omega)
  · rw [ready.constants]; exact allowed.table
  · rw [ready.target]
    intro off align fit
    change (Access.write (output s + 288#64 + BitVec.ofNat 64 off) .double).permitted _ = true
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 288 = 288#64 from rfl, ← BitVec.ofNat_add]
    exact allowed.result _ (by omega) (by change off+8 ≤ 288 at fit; change 288+off+8 ≤ 576; omega)
  · rw [ready.stack]
    intro off align fit
    simpa only [nestedStack, slice, BitVec.add_zero] using
      allowed.stackRead off align (by change off+8 ≤ 224 at fit; change off+8 ≤ 336; omega)
  · rw [ready.stack]
    intro off align fit
    simpa only [nestedStack, slice, BitVec.add_zero] using
      allowed.stackWrite off align (by change off+8 ≤ 224 at fit; change off+8 ≤ 336; omega)

private theorem end_path {s curr : CPU} (placed : Placed s curr) (allowed : Permissions s curr)
    (pc : curr.pc = s.pc + 70#64) (sp : curr.reg 2#5 = savedBase s) :
    Path s curr (observations ((callerLeave 0).map Op.core) curr) (runDecoded ((callerLeave 0).map Op.core) curr) := by
  have body := Path.one placed .wrapper checked_fragments.2.2.2.2.2.1 pc
    (sized_phase_grants (stack_reads allowed sp) wrapper_accesses.2.2.2.2.1)
  have atRet : (runDecoded restoreSlots curr).pc = s.pc + 96#64 := by
    rw [linear_run_pc restoreSlots curr (by decide +kernel), pc, BitVec.add_assoc]
    rfl
  have tail := Path.one (body.keeps_placed placed) .wrapper checked_fragments.2.2.2.2.2.2 atRet
    (no_windows wrapper_accesses.2.2.2.2.2)
  rw [show (callerLeave 0).map Op.core = restoreSlots ++ finish by decide +kernel, observations_append, run_append]
  exact body.append tail

def observation (s : CPU) : List (List Access) :=
  observations prepare s ++ loopObservations (entered s) 36 ++ observations highArgs (copied s) ++
  observations [call] (prepared s) ++ Crypto.BlsFp6NegStandard.RISCV64.observation (child s) ++
  observations ((callerLeave 0).map Op.core) (afterNeg s)

set_option maxHeartbeats 7500000 in
theorem run (s : CPU) (b : Boundary s) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observation s) (complete s) := by
  have ent := entered_effect s
  have prep := prepare_effect s b.outputValid b.sourceValid (Or.inr b.separate) ent
  have ready := ready_callee s b prep
  have done := after_neg s ready
  have start := start_path s placed allowed
  have loop := copy_path s b ent (start.keeps_placed placed) (start.keeps_permissions allowed) 36 (by decide)
  have throughCopy := start.append loop
  have copiedPC : (copied s).pc = s.pc + 58#64 := by
    unfold copied
    rw [(copy_effect s b ent 36 (by decide)).pc, if_pos rfl, ent.pc, BitVec.add_assoc]
    rfl
  have args := Path.one (throughCopy.keeps_placed placed) .wrapper checked_fragments.2.2.2.1 copiedPC
    (no_windows wrapper_accesses.2.2.1)
  have throughArgs := throughCopy.append args
  have branch := Path.one (throughArgs.keeps_placed placed) .wrapper checked_fragments.2.2.2.2.1 prep.pc
    (no_windows wrapper_accesses.2.2.2.1)
  have throughCall : Path s s _ (child s) := throughArgs.append branch
  have atChild := child_pc s prep
  have nested := Crypto.BlsFp6NegStandard.RISCV64.run _ ready.boundary ((throughCall.keeps_placed placed).for_child atChild)
    (callee_permissions s ready (throughCall.keeps_permissions allowed))
  have throughNested := throughCall.append (Path.child atChild nested)
  have ending := end_path (throughNested.keeps_placed placed) (throughNested.keeps_permissions allowed)
    (after_pc s prep done) (after_stack s prep done)
  exact throughNested.append ending

end Crypto.BlsFp12Conjugate.RISCV64
