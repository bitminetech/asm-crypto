import Proofs.KzgDomain.Qualified.ARMRootPair
import Proofs.KzgEvalToCoeff.ARMRootsRun

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Crypto.Kzg.EvalToCoeff.ARM64
open Arm64 (Instr Program State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.Domain.Qualified.ARM64 (completed_trace)

private theorem read_word_room {prog : Arm64.Program} {off : Nat} {word : BitVec 32}
    (h : prog.readWordOff off = some word) : off % 4 = 0 ∧ off + 4 ≤ prog.code.length := by
  unfold Arm64.Program.readWordOff at h
  split at h
  · contradiction
  · rename_i aligned
    have alignment : off % 4 = 0 := by simpa only [not_not] using aligned
    split at h
    · rename_i a b c d rest shape
      have size := congrArg List.length shape
      simp only [List.length_drop, List.length_cons] at size
      exact ⟨alignment, by omega⟩
    · contradiction

private theorem fetch_beyond {base pc : Word} {program : Program}
    (place : program.base = base) (codeFits : program.code.length ≤ (pc - base).toNat) :
    program.fetch pc = none := by
  cases hit : program.fetch pc with
  | none => rfl
  | some op =>
    unfold Program.fetch at hit
    split at hit
    · contradiction
    · change (program.readWordOff (pc - program.base).toNat).bind Arm64.decode = some op at hit
      cases bytes : program.readWordOff (pc - program.base).toNat with
      | none => rw [bytes] at hit; contradiction
      | some bytes =>
        have bound := (read_word_room bytes).2
        rw [place] at bound
        omega

private theorem cancelled_offsets (base a b : Word) :
    (base + a) - (base + b) = a - b := by
  rw [← BitVec.sub_sub, BitVec.add_comm base a, BitVec.add_sub_cancel]

private def imageDelta : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code → Word
  | .roots => BitVec.ofInt 64 arm64RootsDelta
  | .fromU64 => BitVec.ofInt 64 arm64RootsDelta + BitVec.ofInt 64 Crypto.Kzg.RootsOfUnity.Qualified.arm64FromU64Delta
  | .power => BitVec.ofInt 64 arm64RootsDelta + BitVec.ofInt 64 Crypto.Kzg.RootsOfUnity.Qualified.arm64PowerDelta
  | .multiply => BitVec.ofInt 64 arm64RootsDelta + BitVec.ofInt 64 Crypto.Kzg.RootsOfUnity.Qualified.arm64MultiplyDelta

private theorem image_origin (base : Word) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).base = base + imageDelta tag := by
  cases tag
  · rfl
  all_goals
    unfold imageDelta
    rw [← BitVec.add_assoc]
    rfl

private theorem image_size (base : Word) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).code.length =
      (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt 0 tag).code.length := by
  cases tag <;> simp only [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt,
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.image, Crypto.Kzg.FrFromU64.ARM64.codeImage,
    Crypto.Kzg.FrPow.ARM64.powerImage, Crypto.Kzg.FrMul.ARM64.program, Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]

private theorem roots_return_outside (base : Word) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).fetch (base + 52#64) = none := by
  apply fetch_beyond (image_origin base tag)
  rw [cancelled_offsets, image_size base tag]
  cases tag <;> decide +kernel

theorem paired_roots_trace {base : Word} {s t a a' b b' : State} {left : Invocation base s} {right : Invocation base t}
    {envA : Environment base s} {envB : Environment base t}
    {tickA tickB : Nat} {traceA traceB : List InstructionObservation}
    (runA : RootsRun (start := a) left envA tickA traceA a')
    (runB : RootsRun (start := b) right envB tickB traceB b')
    (stack : s.sp = t.sp) (output : s.readReg64 .x1 = t.readReg64 .x1) : traceA = traceB := by
  have ra := roots_entry_registers base s
  have rb := roots_entry_registers base t
  have sharedStack : (rootsEntry base s).sp = (rootsEntry base t).sp :=
    ra.2.1.trans ((congrArg (· - 96#64) stack).trans rb.2.1.symm)
  have sharedInput : (rootsEntry base s).readReg64 .x0 = (rootsEntry base t).readReg64 .x0 :=
    ra.2.2.1.trans ((congrArg (fun pc => inputAddress pc arm64RootsOrderDelta)
      (left.pc.trans right.pc.symm)).trans rb.2.2.1.symm)
  have sharedOutput : (rootsEntry base s).readReg64 .x1 = (rootsEntry base t).readReg64 .x1 :=
    ra.2.2.2.1.trans (output.trans rb.2.2.2.1.symm)
  have linkA : (rootsEntry base s).readReg64 .lr = base + 52#64 := ra.2.2.2.2.2.1
  have linkB : (rootsEntry base t).readReg64 .lr = base + 52#64 := rb.2.2.2.2.2.1
  obtain ⟨u, v, trace, _, pairedA, pairedB, retU, retV⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.domain_paired_replay
      left.native_roots.borrowed right.native_roots.borrowed sharedStack sharedInput sharedOutput (linkA.trans linkB.symm)
  obtain ⟨endA, rawA, sameA, _⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path pairedA (rootsEntry base s) rfl
  obtain ⟨endB, rawB, sameB, _⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path pairedB (rootsEntry base t) rfl
  rw [sameA] at retU
  rw [sameB] at retV
  obtain ⟨_, serialA, retA⟩ := runA.serial
  obtain ⟨_, serialB, retB⟩ := runB.serial
  exact (completed_trace (roots_return_outside base) serialA rawA retA (retU.trans linkA)).trans
    (completed_trace (roots_return_outside base) rawB serialB (retV.trans linkB) retB)

end Crypto.Kzg.EvalToCoeff.ARM64
