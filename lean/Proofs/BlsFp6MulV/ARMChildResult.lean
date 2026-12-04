import Proofs.BlsFp6MulV.ARMChild

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFp6Neg (fp2Region readFp2 readFp6)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (InstructionObservation caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp2Add (Coefficients)

set_option maxRecDepth 18000
attribute [local irreducible] childEntry arguments

structure Child (s : Arm64.State) (trace : Crypto.BlsFp2MulNr.ARM64.Trace) : Prop where
  route : Crypto.BlsFp2MulNr.ARM64.Route (s.pc + BitVec.ofInt 64 arm64CalleeDelta) (childEntry s) trace
  result : readFp2 (afterChild s).mem (temporary s) = Crypto.BlsFp2MulNr.multiplyNonresidue (readFp6 s.mem (input s)).c2
  returns : (afterChild s).pc = s.pc + 52#64
  sp : (afterChild s).sp = temporary s
  live : (afterChild s).status = .Running
  dst : (afterChild s).readReg64 .x19 = output s
  src : (afterChild s).readReg64 .x20 = input s
  readable : ∀ addr, s.mem.canRead addr 8 = true → (afterChild s).mem.canRead addr 8 = true
  writable : ∀ addr, s.mem.canWrite addr 8 = true → (afterChild s).mem.canWrite addr 8 = true
  preserves : ∀ addr, ¬(innerStack s).Contains addr → ¬(localResult s).Contains addr →
    (afterChild s).mem.cells addr = (frameMem s 96#64).cells addr

set_option maxHeartbeats 4500000 in
theorem child_effect (s : Arm64.State) (b : Boundary s) (p : Prepared s (arguments s))
    (loaded : Crypto.BlsFp2MulNr.ARM64.Loaded (s.pc + BitVec.ofInt 64 arm64CalleeDelta) (childEntry s)) :
    ∃ trace, Child s trace := by
  let t := childEntry s
  have e := placed_child s p
  obtain ⟨boundary, copyAccess, returnAccess, align, canWrite⟩ := child_permissions s b p
  have liveAlign : (t.sp - 96#64) &&& 15#64 = 0#64 := beq_iff_eq.mp returnAccess.align
  have pre := Crypto.BlsFp2MulNr.ARM64.prepared t align liveAlign canWrite
  have sub := Crypto.BlsFp2MulNr.ARM64.subtract_effect t boundary pre
  have add := Crypto.BlsFp2MulNr.ARM64.add_effect t boundary sub
  have copied := Crypto.BlsFp2MulNr.ARM64.copy_effect t boundary copyAccess add
  have fin := Crypto.BlsFp2MulNr.ARM64.serial_abi t boundary returnAccess add copied
  have localCode : Crypto.BlsFp2MulNr.ARM64.Loaded t.pc t := by
    change Crypto.BlsFp2MulNr.ARM64.Loaded (childEntry s).pc (childEntry s)
    rwa [e.1]
  obtain ⟨trace, found⟩ := Crypto.BlsFp2MulNr.ARM64.run t localCode returnAccess.live pre sub add fin
  have route : Crypto.BlsFp2MulNr.ARM64.Route (s.pc + BitVec.ofInt 64 arm64CalleeDelta) t trace := by
    change Crypto.BlsFp2MulNr.ARM64.Route (childEntry s).pc (childEntry s) trace at found
    rwa [e.1] at found
  have effect := Crypto.BlsFp2MulNr.ARM64.result_words t boundary add copied
  have savedResult : Crypto.BlsFp2MulNr.ARM64.readCoefficients (afterChild s).mem (output t) =
      Crypto.BlsFp2MulNr.multiplyNonresidue (readFp6 s.mem (input s)).c2 := by
    rw [afterChild, fin.memory]
    exact effect.trans (congrArg Crypto.BlsFp2MulNr.multiplyNonresidue (child_inputs s b p))
  refine ⟨trace, ⟨route, ?_, fin.returns.trans e.2.1, fin.sp.trans e.2.2.2.1, fin.running, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← e.2.2.2.2.2.1]
    exact savedResult
  · exact (fin.saved 2).trans (((child_branch s).registers .x19 (by decide)).trans p.savedDst)
  · exact (fin.saved 3).trans (((child_branch s).registers .x20 (by decide)).trans p.savedSrc)
  · intro addr allowed
    change (Crypto.BlsFp2MulNr.ARM64.complete t).mem.canRead addr 8 = true
    rw [fin.memory, copied.memory, add.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (by
        change t.mem.canRead addr 8 = true
        rw [e.2.2.1]; exact writeWords_canRead _ _ _ _ _ _ allowed))))
  · intro addr allowed
    change (Crypto.BlsFp2MulNr.ARM64.complete t).mem.canWrite addr 8 = true
    rw [fin.memory, copied.memory, add.memory]
    simp only [Crypto.BlsFpNeg.ARM64.writeWords, Crypto.BlsFp12Conjugate.copyWords, frameMem, writeWords_canWrite]
    change t.mem.canWrite addr 8 = true
    rw [e.2.2.1, frameMem, writeWords_canWrite]
    exact allowed
  · intro addr awayStack awayOut
    let n := Crypto.BlsFp2MulNr.ARM64.frame t
    have nValid : n.Valid :=
      slice_valid _ 48 96 boundary.stackValid (by change 48+96 ≤ 144; decide) (by decide)
    have beforeFrame : ¬n.Contains addr := by
      intro h
      apply awayStack
      rw [← inner_region s p]
      exact slice_inside _ 48 96 boundary.stackValid (by change 48+96 ≤ 144; decide) (by decide) _ h
    have d := caller_outside_delta _ nValid addr beforeFrame
    change 96 ≤ (addr - (Crypto.BlsFp2MulNr.ARM64.frame t).base).toNat at d
    rw [Crypto.BlsFp2MulNr.ARM64.frame_base] at d
    have awayTemp : ¬(Crypto.BlsFp2MulNr.ARM64.field (Crypto.BlsFp2MulNr.ARM64.temporary t)).Contains addr := by
      intro h
      apply awayStack
      rw [← inner_region s p]
      exact slice_inside _ 0 48 boundary.stackValid (by change 0+48 ≤ 144; decide) (by decide) _
        ((Crypto.BlsFp2MulNr.ARM64.scratch_slice t).symm ▸ h)
    have awayOutput : ¬(Crypto.BlsFp2MulNr.ARM64.extension (output t)).Contains addr := by
      change ¬(fp2Region (output (childEntry s))).Contains addr
      rw [e.2.2.2.2.2.1, ← local_region]
      exact awayOut
    change (Crypto.BlsFp2MulNr.ARM64.complete t).mem.cells addr = _
    rw [fin.memory, Crypto.BlsFp2MulNr.ARM64.copy_outside t boundary add copied addr awayTemp awayOutput]
    exact (writeWords_outside t.mem _ _ 12 addr d).trans (congrArg (fun m : Arm64.Memory => m.cells addr) e.2.2.1)

end Crypto.BlsFp6MulV.ARM64
