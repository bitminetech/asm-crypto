import Proofs.Ed25519Verify.ARM64RootDecode
import Proofs.Ed25519Verify.ARM64ViewedSchedule

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (releaseLocals release_locals addImm)
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode restore_code_events savedRegister read64_eq_of_cells)
open Crypto.BlsFp12Mul.ARM64 (view code_view view_reg view_sp view_live)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restricted_read64)
open private replayEvents replayLocal from Proofs.Ed25519Verify.ARM64RootEntry

private def stepEvent (pc sp : Word) (i : Nat) (accesses : List DataAccess) : InstructionObservation :=
  ⟨pc + BitVec.ofNat 64 (4 * i), pc + BitVec.ofNat 64 (4 * (i + 1)), sp, sp, accesses⟩

private def transferPair (write : Bool) (address : Word) : List DataAccess :=
  [⟨write, address, 8⟩, ⟨write, address + 8#64, 8⟩]

def restoreTrace (pc sp link : Word) : List InstructionObservation :=
  let saved := sp + 608#64
  let finalSP := saved + 96#64
  [⟨pc, pc + 4#64, sp, saved, []⟩,
   stepEvent pc saved 1 (transferPair false (saved + 80#64)),
   stepEvent pc saved 2 (transferPair false (saved + 64#64)),
   stepEvent pc saved 3 (transferPair false (saved + 48#64)),
   stepEvent pc saved 4 (transferPair false (saved + 32#64)),
   stepEvent pc saved 5 (transferPair false (saved + 16#64)),
   ⟨pc + 24#64, pc + 28#64, saved, finalSP, transferPair false saved⟩,
   ⟨pc + 28#64, link, finalSP, finalSP, []⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem restoreTrace_shape {root s : State} (frame : SavedFrame root s) :
    decodedEvents restore s = restoreTrace s.pc s.sp (root.readReg64 .lr) := by
  let released := releaseLocals s 608#12
  have align : released.spAligned = true := frame.aligned
  have reads : ∀ i : Fin 12, released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := frame.readable
  have saved : released.mem.read64 (released.sp + 8#64) = root.readReg64 .lr := frame.slots 1
  change instructionObservation (addImm .sp .sp 608#12) s ::
    decodedEvents (restoreCode 96#64) (execute (addImm .sp .sp 608#12) s) = _
  rw [release_locals, restore_code_events _ _ align reads, saved]
  change (⟨s.pc, (execute (addImm .sp .sp 608#12) s).pc, s.sp,
    (execute (addImm .sp .sp 608#12) s).sp, []⟩ : InstructionObservation) :: _ = _
  rw [release_locals]
  change
    [⟨s.pc, s.pc + 4#64, s.sp, s.sp + 608#64, []⟩,
      ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp + 608#64, s.sp + 608#64,
        transferPair false (s.sp + 608#64 + 80#64)⟩,
      ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp + 608#64, s.sp + 608#64,
        transferPair false (s.sp + 608#64 + 64#64)⟩,
      ⟨s.pc + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 4#64,
        s.sp + 608#64, s.sp + 608#64, transferPair false (s.sp + 608#64 + 48#64)⟩,
      ⟨s.pc + 4#64 + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64,
        s.sp + 608#64, s.sp + 608#64, transferPair false (s.sp + 608#64 + 32#64)⟩,
      ⟨s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64,
        s.sp + 608#64, s.sp + 608#64, transferPair false (s.sp + 608#64 + 16#64)⟩,
      ⟨s.pc + 4#64 + 20#64, s.pc + 4#64 + 24#64, s.sp + 608#64, s.sp + 608#64 + 96#64,
        transferPair false (s.sp + 608#64)⟩,
      ⟨s.pc + 4#64 + 24#64, root.readReg64 .lr, s.sp + 608#64 + 96#64, s.sp + 608#64 + 96#64, []⟩] =
    restoreTrace s.pc s.sp (root.readReg64 .lr)
  simp only [restoreTrace, stepEvent, BitVec.add_assoc]
  rfl


def exitBorrow (base root : Word) : BorrowScope :=
  ⟨fun p => (verifyText base).Contains p ∨ (savedArea root).Contains p, fun _ => False⟩

structure ExitInput (base : Word) (scope : BorrowScope) (root s : State) : Prop where
  pc : s.pc = base + 384#64
  live : s.status = .Running
  code : (program base).CodeLoaded s.mem
  ownsText : ∀ p, (verifyText base).Contains p → scope.protected p
  textFits : (verifyText base).Valid
  ownsSaved : ∀ p, (savedArea root.sp).Contains p → scope.protected p
  savedFits : (savedArea root.sp).Valid
  saved : SavedFrame root s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem exit_scheduled {base : Word} {scope : BorrowScope} {root s : State}
    (input : ExitInput base scope root s)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ (restoreTrace s.pc s.sp (root.readReg64 .lr)) ⟨out, fpcr⟩) ∧
      out.sp = root.sp ∧ out.pc = root.readReg64 .lr ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = root.readReg64 (savedRegister i.val)) ∧
      out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧ out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.status = .Running ∧
      (∀ p, scope.protected p → out.mem.cells p = s.mem.cells p) := by
  let child := exitBorrow base root.sp
  let clipped := view child s
  have slice : savedArea root.sp = (⟨root.sp - 96#64, 96⟩ : Region) :=
    stackRegion_slice root.sp 1920 1824 96 (by decide)
  have address : s.sp + 608#64 = root.sp - 96#64 := by rw [input.saved.stack]; bv_omega
  have ownsReads (i : Fin 12) (j : Nat) (fits : j < 8) :
      child.protected (s.sp + 608#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) := by
    apply Or.inl
    apply Or.inr
    rw [slice, address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (slice ▸ input.savedFits) _
      (by change 8 * i.val + j < 96; have := i.isLt; omega)
  have frame : SavedFrame root clipped := by
    refine ⟨input.saved.stack, input.saved.aligned, ?_, ?_⟩
    · exact fun i => (restricted_read (ownsReads i)).trans (input.saved.readable i)
    · intro i
      exact (restricted_read64 child s.mem _).trans (input.saved.slots i)
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view input.code
    intro i hi
    have size : (program base).code.length = entryExtent := by
      change (program 0#64).code.length = entryExtent
      decide +kernel
    rw [size] at hi
    exact .inl (.inl (caller_region_contains_offset _ input.textFits i hi))
  obtain ⟨events, replays, _, restored⟩ := return_replay (root := root) (ready := clipped) input.pc input.live code frame
  have shape : events = restoreTrace s.pc s.sp (root.readReg64 .lr) := by
    rw [replayEvents replays, restoreTrace_shape frame]
    rfl
  have run := replayLocal replays (by decide +kernel)
  have includes : ∀ p, child.protected p → scope.protected p := by
    rintro p ((inText | saved) | empty)
    · exact input.ownsText p inText
    · exact input.ownsSaved p saved
    · contradiction
  obtain ⟨out, serial, schedule, _, _, registers, _, _, untouched⟩ :=
    schedule_narrow run includes (fun _ impossible => impossible.elim) env tick
  have field (r : Reg) : out.readReg64 r = (runDecoded restore clipped).readReg64 r :=
    (projection_read64 out r).symm.trans ((congrArg (fun st : State => st.readReg64 r) registers).symm.trans
      (projection_read64 (runDecoded restore clipped) r))
  have other : (runDecoded restore clipped).fpsr = s.fpsr ∧ (runDecoded restore clipped).tpidrEl0 = s.tpidrEl0 := by
    change (runDecoded (Crypto.Poly1305.ARM64.callerLeave 608#12) clipped).fpsr = s.fpsr ∧
      (runDecoded (Crypto.Poly1305.ARM64.callerLeave 608#12) clipped).tpidrEl0 = s.tpidrEl0
    have actual := Crypto.Poly1305.ARM64.leave_caller clipped 608#12 frame.aligned frame.readable
    rw [actual]
    exact ⟨rfl, rfl⟩
  exact ⟨out, fun fpcr => shape ▸ schedule fpcr,
    (congrArg State.sp registers).symm.trans restored.stack,
    (congrArg State.pc registers).symm.trans restored.link,
    fun i => (field _).trans (restored.saved i), (field _).trans restored.platform,
    (congrArg State.vregs registers).symm.trans restored.vectors,
    (congrArg State.fpsr registers).symm.trans other.1,
    (congrArg State.tpidrEl0 registers).symm.trans other.2,
    (field _).trans restored.statusWord, (congrArg State.status registers).symm.trans (restored.status.trans input.live),
    fun p h => untouched p h id⟩

end Crypto.Ed25519.Verify.ARM64
