import Proofs.KzgDomain.ARMRootPublic
import Proofs.KzgDomain.ARMRootsRun

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (Instr Program State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

private theorem memory_decodes {p : Program} {s : State} {inst : Instr}
    (fetched : p.fetchMem s.mem s.pc = some inst) : Arm64.decode (s.mem.read32 s.pc) = some inst := by
  unfold Program.fetchMem at fetched
  split at fetched
  · contradiction
  · split at fetched
    · contradiction
    · split at fetched
      · contradiction
      · exact fetched

theorem completed_trace {CodeTag : Type} {images : CodeTag → Program} {s t u : State}
    {left right : List InstructionObservation} {target : Word}
    (stopped : ∀ code, (images code).fetch target = none)
    (one : LinkedExecution images s left t) (two : LinkedExecution images s right u)
    (returnA : t.pc = target) (returnB : u.pc = target) : left = right := by
  induction one generalizing u right with
  | nil s _ =>
    cases two with
    | nil => rfl
    | step _ _ declared _ _ =>
      rw [returnA, stopped] at declared
      contradiction
  | @step s t op tag tail admitted running declared fetched rest ih =>
    cases two with
    | nil =>
      rw [returnB, stopped] at declared
      contradiction
    | @step _ _ other _ _ allowed ready site actual remaining =>
      have same := Option.some.inj ((memory_decodes fetched).symm.trans (memory_decodes actual))
      subst other
      rw [ih remaining returnA returnB]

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

private def imageDelta : Crypto.Kzg.RootsOfUnity.ARM64.Code → Word
  | .roots => -4176#64
  | .fromU64 => -4480#64
  | .inverse => -4848#64
  | .power => -5088#64
  | .multiply => -6256#64

private theorem image_origin (base : Word) (tag : Crypto.Kzg.RootsOfUnity.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.ARM64.imageAt (rootsBase base) tag).base = base + imageDelta tag := by
  cases tag
  · change base + (-4176#64) = _
    rfl
  · change (base + (-4176#64)) + (-304#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change (base + (-4176#64)) + (-912#64) - (-240#64) = _
    rw [BitVec.sub_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change (base + (-4176#64)) + (-912#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change (base + (-4176#64)) + (-2080#64) = _
    rw [BitVec.add_assoc]
    rfl

set_option maxRecDepth 15000 in
private theorem image_size (base : Word) (tag : Crypto.Kzg.RootsOfUnity.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.ARM64.imageAt (rootsBase base) tag).code.length =
      (Crypto.Kzg.RootsOfUnity.ARM64.imageAt 0 tag).code.length := by
  apply congrArg List.length
  cases tag <;> simp only [Crypto.Kzg.RootsOfUnity.ARM64.imageAt, Crypto.Kzg.RootsOfUnity.ARM64.image,
    Crypto.Kzg.FrFromU64.ARM64.codeImage, Crypto.Kzg.FrInverse.ARM64.inverseImage,
    Crypto.Kzg.FrInverse.ARM64.powerImage, Crypto.Kzg.FrMul.ARM64.program,
    Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]

set_option maxRecDepth 15000 in
theorem roots_return_outside (base : Word) (tag : Crypto.Kzg.RootsOfUnity.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.ARM64.imageAt (rootsBase base) tag).fetch (base + 0x28#64) = none := by
  apply fetch_beyond (image_origin base tag)
  rw [cancelled_offsets, image_size base tag]
  cases tag <;> decide +kernel

theorem paired_roots_trace {base : Word} {s t a a' b b' : State} {left : Invocation base s} {right : Invocation base t}
    {envA : Crypto.ARM64.Imported.BorrowEnvironment (scope base s) (fun _ => True)}
    {envB : Crypto.ARM64.Imported.BorrowEnvironment (scope base t) (fun _ => True)}
    {tickA tickB : Nat} {traceA traceB : List InstructionObservation}
    (runA : RootsRun left envA tickA a traceA a') (runB : RootsRun right envB tickB b traceB b')
    (stack : s.sp = t.sp) (output : s.readReg64 .x0 = t.readReg64 .x0) : traceA = traceB := by
  have regsA := roots_entry_registers base s
  have regsB := roots_entry_registers base t
  have sharedStack : (viewedRoots base s).sp = (viewedRoots base t).sp :=
    regsA.2.1.trans ((congrArg (· - 96#64) stack).trans regsB.2.1.symm)
  have sharedOutput : (viewedRoots base s).readReg64 .x0 = (viewedRoots base t).readReg64 .x0 :=
    regsA.2.2.1.trans (output.trans regsB.2.2.1.symm)
  have linkA : (viewedRoots base s).readReg64 .lr = base + 0x28#64 := regsA.2.2.2.2.2.1
  have linkB : (viewedRoots base t).readReg64 .lr = base + 0x28#64 := regsB.2.2.2.2.2.1
  obtain ⟨u, v, trace, _, pairedA, pairedB, retU, retV⟩ := Crypto.Kzg.RootsOfUnity.ARM64.paired_with_returns
    left.native_roots right.native_roots sharedStack sharedOutput (linkA.trans linkB.symm)
  obtain ⟨_, serialA, retA⟩ := runA.serial
  obtain ⟨_, serialB, retB⟩ := runB.serial
  exact (completed_trace (roots_return_outside base) serialA pairedA (retA.trans linkA) (retU.trans linkA)).trans
    (completed_trace (roots_return_outside base) pairedB serialB (retV.trans linkB) (retB.trans linkB))

end Crypto.Kzg.Domain.ARM64
