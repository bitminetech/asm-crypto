import Proofs.BlsG1Neg.ARM64CopyPair

namespace Crypto.BlsG1Neg.ARM64

open Crypto.ARM64.Imported


def pairCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => copyPair ++ pairCode n

def copiedPairs : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n + 1, s => copiedPairs n (copyPairState s)

def WordGrants (m : Arm64.Memory) (src dst : Word) (count : Nat) : Prop :=
  ∀ i < count, m.canRead (src + BitVec.ofNat 64 (8 * i)) 8 = true ∧
    m.canWrite (dst + BitVec.ofNat 64 (8 * i)) 8 = true

theorem pair_memory (s : Arm64.State) :
    (copyPairState s).mem = copyPairMemory s.mem (s.readReg64 .x11) (s.readReg64 .x12) := rfl

theorem pair_cursors (s : Arm64.State) :
    (copyPairState s).readReg64 .x11 = s.readReg64 .x11 + 16#64 ∧
      (copyPairState s).readReg64 .x12 = s.readReg64 .x12 + 16#64 := by
  simp (config := {decide := true}) [copyPairState, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem pair_frame (s : Arm64.State) :
    (copyPairState s).sp = s.sp ∧ (copyPairState s).status = s.status ∧
      (copyPairState s).pc = s.pc + 8#64 := by
  exact ⟨rfl, rfl, rfl⟩

private theorem advance_word (a : Word) (i : Nat) :
    a + 16#64 + BitVec.ofNat 64 (8 * i) = a + BitVec.ofNat 64 (8 * (i + 2)) := by
  have eq : 8 * (i + 2) = 16 + 8 * i := by omega
  rw [eq, BitVec.add_assoc, BitVec.ofNat_add]

theorem next_grants {s : Arm64.State} {n : Nat}
    (grant : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2 * (n + 1))) :
    WordGrants (copyPairState s).mem ((copyPairState s).readReg64 .x11)
      ((copyPairState s).readReg64 .x12) (2 * n) := by
  intro i inside
  obtain ⟨src, dst⟩ := pair_cursors s
  rw [src, dst, advance_word, advance_word, pair_memory]
  obtain ⟨read, write⟩ := grant (i + 2) (by omega)
  exact ⟨canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ read), by simp [copyPairMemory, write]⟩

theorem copy_pairs (n : Nat) (s : Arm64.State)
    (grant : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2 * n)) :
    runDecoded (pairCode n) s = copiedPairs n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have zero := grant 0 (by omega)
    have one := grant 1 (by omega)
    change s.mem.canRead (s.readReg64 .x11 + 0#64) 8 = true ∧ s.mem.canWrite (s.readReg64 .x12 + 0#64) 8 = true at zero
    rw [BitVec.add_zero, BitVec.add_zero] at zero
    have step := copy_pair s zero.1 one.1 zero.2 one.2
    simp only [pairCode, runDecoded, List.foldl_append]
    change runDecoded (pairCode n) (runDecoded copyPair s) = _
    rw [step]
    exact ih _ (next_grants grant)

end Crypto.BlsG1Neg.ARM64
