import Proofs.BlsFp12Conjugate.ARMPath

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp6Neg (laneRegion read_written)
open Crypto.BlsFpNeg (negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem restoreCode writeWords_outside)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.ChaCha20.ARM64 (execute)

private theorem serial_low {base : Word} {c : Invocation base}
    (start : Prepared c.cpu (prepared c.cpu)) (ready : CalleeReady c) (done : Returned c) :
    readFp6 (afterNeg c.cpu).mem (targetAddr c.cpu) = readFp6 c.cpu.mem (sourceAddr c.cpu) := by
  calc
    _ = readFp6 (prepared c.cpu).mem (targetAddr c.cpu) := by
      apply readFp6_agree _ _ _ (low_valid c.targetValid)
      intro addr inside
      apply done.keeps_outside ready addr
      intro highOutput
      exact low_high_separate c.targetValid (Or.inl rfl) addr ⟨inside, highOutput⟩
    _ = readFp6 (frameMem c.cpu 96#64) (sourceAddr c.cpu) := by
      rw [start.memory]
      exact copied_fp6 _ _ _
    _ = _ := by
      apply readFp6_agree _ _ _ (low_valid c.sourceValid)
      intro addr inside
      rw [frameMem]
      apply writeWords_outside
      apply Crypto.ARM64.Imported.caller_outside_delta _ c.frameValid
      exact fun overlap => c.frameInput addr ⟨overlap, held_low inside⟩

set_option maxRecDepth 10000 in
private theorem collect_negation (m : Arm64.Memory) (src : Word) :
    Crypto.BlsFp6Neg.ARM64.collect (fun lane => negateWords (readWords m (laneRegion src lane).base)) =
      Crypto.BlsFp6Neg.negateCoefficients (readFp6 m src) := rfl

set_option maxRecDepth 12000 in
private theorem serial_high {base : Word} {c : Invocation base} (ready : CalleeReady c) (done : Returned c) :
    readFp6 (afterNeg c.cpu).mem (highAddress (targetAddr c.cpu)) =
      Crypto.BlsFp6Neg.negateCoefficients (readFp6 c.cpu.mem (highAddress (sourceAddr c.cpu))) := by
  let fromInput (i : Fin 6) := negateWords (readWords c.cpu.mem (laneRegion (highAddress (sourceAddr c.cpu)) i).base)
  rw [← collect_negation, ← ready.target]
  unfold readFp6 Crypto.BlsFp6Neg.ARM64.readCoefficients
  apply congrArg Crypto.BlsFp6Neg.ARM64.collect
  funext i
  rw [done.memory]
  change readWords
    (Crypto.BlsFp6Neg.writePrefix (called c.cpu).mem (targetAddr (called c.cpu))
      (Crypto.BlsFp6Neg.ARM64.laneAnswer (called c.cpu)) 6) (laneRegion (targetAddr (called c.cpu)) i).base =
    fromInput i
  have valid : (Crypto.BlsFp6Neg.fullRegion (targetAddr (called c.cpu))).Valid :=
    ready.boundary.destination
  rw [read_written _ _ _ valid i 6 i.isLt]
  unfold Crypto.BlsFp6Neg.ARM64.laneAnswer fromInput Crypto.BlsFp6Neg.ARM64.leftAddr
  exact congrArg negateWords (ready.words i)

set_option maxRecDepth 12000 in
theorem serial_value {base : Word} {c : Invocation base}
    (p : Prepared c.cpu (prepared c.cpu)) (ready : CalleeReady c) (done : Returned c) (fin : SerialABI c) :
    (readLimbs (complete c.cpu).mem (targetAddr c.cpu)).values =
      reference (readLimbs c.cpu.mem (sourceAddr c.cpu)).bytes := by
  rw [fin.memory]
  simp only [readLimbs, Limbs.values, Limbs.bytes, reference]
  rw [readFp6_common (afterNeg c.cpu).mem, readFp6_common (afterNeg c.cpu).mem,
    readFp6_common c.cpu.mem, readFp6_common c.cpu.mem]
  rw [serial_low p ready done, serial_high ready done]
  have valid : (readFp6 c.cpu.mem (highAddress (sourceAddr c.cpu))).canonical := by
    rw [← readFp6_common]
    exact c.canonicalInput.2
  exact conjugate_values _ _ valid

theorem serial_outside {base : Word} {c : Invocation base}
    (p : Prepared c.cpu (prepared c.cpu)) (ready : CalleeReady c) (done : Returned c) (fin : SerialABI c)
    (addr : Word) (outside : ¬(scopeAt base c.cpu).exclusive addr) :
    (complete c.cpu).mem.cells addr = c.cpu.mem.cells addr := by
  rw [fin.memory]
  exact (done.keeps_outside ready addr (fun inside => outside (.inl (held_high c.targetValid inside)))).trans
    (p.keeps_cells addr c.frameValid c.targetValid (fun inside => outside (.inr inside))
      (fun inside => outside (.inl (held_low inside))))

def Platform (s t : Arm64.State) : Prop :=
  t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18

private theorem branch_platform (s : Arm64.State) : RegisterFrame (fun n => n == 18) s (runDecoded [call] s) := by
  change RegisterFrame (fun n => n == 18) s (execute call s)
  rw [call, call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r same
  have number : r.toNat = 18 := beq_iff_eq.mp same
  have fixed : r = 18#5 := BitVec.eq_of_toNat_eq number
  subst r
  rfl

set_option maxRecDepth 22000 in
theorem serial_platform (s : Arm64.State) : Platform s (complete s) := by
  have prelude : RegisterFrame (fun n => n == 18) s (prepared s) :=
    decoded_register_frame _ beforeCall s (by decide +kernel)
  have jump := branch_platform (prepared s)
  have negate : RegisterFrame (fun n => n == 18) (called s) (afterNeg s) :=
    decoded_register_frame _ negCode (called s) (by decide +kernel)
  have finish : RegisterFrame (fun n => n == 18) (afterNeg s) (complete s) :=
    decoded_register_frame _ (restoreCode 96#64) (afterNeg s) (by decide +kernel)
  exact ⟨finish.vectors.trans (negate.vectors.trans (jump.vectors.trans prelude.vectors)),
    finish.fpsr.trans (negate.fpsr.trans (jump.fpsr.trans prelude.fpsr)),
    finish.threadPointer.trans (negate.threadPointer.trans (jump.threadPointer.trans prelude.threadPointer)),
    (finish.regs 18#5 (by decide)).trans ((negate.regs 18#5 (by decide)).trans
      ((jump.regs 18#5 (by decide)).trans (prelude.regs 18#5 (by decide))))⟩

end Crypto.BlsFp12Conjugate.ARM64
