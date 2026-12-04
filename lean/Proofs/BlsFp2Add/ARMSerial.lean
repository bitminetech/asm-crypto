import Proofs.BlsFp2Add.ARMEffects
import Proofs.BlsFpAdd.ARMTrace
import Proofs.Poly1305.ARM64Local

namespace Crypto.BlsFp2Add.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpAdd (addResidues)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.ARM64.Imported (runDecoded allPerm_true_iff)
open Crypto.Poly1305.ARM64 (run_append sequential localInstruction local_running_before linear_pc)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_canRead writeWords_canWrite)

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

private theorem before_running (ops : List Arm64.Instr) (s : Arm64.State)
    (valid : ops.all (fun i => localInstruction i && sequential i) = true)
    (running : (runDecoded ops s).status = .Running) : s.status = .Running := by
  induction ops generalizing s with
  | nil => exact running
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    exact local_running_before op valid.1.1 s (ih _ valid.2 running)

private theorem pc_after (body : List Arm64.Instr) (s : Arm64.State)
    (valid : body.all (fun i => localInstruction i && sequential i) = true)
    (running : (runDecoded body s).status = .Running) :
    (runDecoded body s).pc = s.pc + BitVec.ofNat 64 (4 * body.length) := by
  induction body generalizing s with
  | nil => simp [runDecoded]
  | cons i body ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    let after := Arm64.execInstWithSvc Arm64.noSyscalls i s
    change (runDecoded body after).status = .Running at running
    change (runDecoded body after).pc = _
    have live : after.status = .Running := before_running body after valid.2 running
    rw [ih after valid.2 running, linear_pc i valid.1.2 s live]
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl

private def keepArgument (i : Nat) : Bool := decide (i ≤ 2 ∨ i = 30)

private theorem phase_keeps_arguments (high : Bool) (s : Arm64.State) :
    let out := runDecoded (phase high) s
    out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have safe : (phase high).all (Crypto.AES128CTR.ARM64.preservesRegisters keepArgument) = true := by
    cases high <;> decide +kernel
  have saved := decoded_register_frame keepArgument (phase high) s safe
  exact ⟨saved.regs 0 (by decide), saved.regs 1 (by decide), saved.regs 2 (by decide), saved.regs 30 (by decide)⟩

private theorem reads_after (m : Arm64.Memory) (dst p : Word) (w : Words) (ok : Reads m p) :
    Reads (writeWords m dst w) p := by
  intro i
  exact writeWords_canRead m dst (nthWord w) 6 _ 8 (ok i)

private theorem writes_after (m : Arm64.Memory) (dst p : Word) (w : Words) (ok : Writes m p) :
    Writes (writeWords m dst w) p := by
  intro i
  exact (writeWords_canWrite m dst (nthWord w) 6 _ 8).trans (ok i)

set_option maxHeartbeats 3000000 in
theorem original_words (m : Arm64.Memory) (dst p : Word) (w : Words)
    (away : ∀ j : Fin 48, 48 ≤ (p + BitVec.ofNat 64 j.val - dst).toNat) :
    readWords (writeWords m dst w) p = readWords m p := by
  have word (off : Nat) (fit : off + 8 ≤ 48) :
      (writeWords m dst w).read64 (p + BitVec.ofNat 64 off) = m.read64 (p + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro byte
    apply writeWords_outside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact away ⟨off + byte.val, by have := byte.isLt; omega⟩
  have zero := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zero
  have h8 := word 8 (by decide)
  have h16 := word 16 (by decide)
  have h24 := word 24 (by decide)
  have h32 := word 32 (by decide)
  have h40 := word 40 (by decide)
  change (writeWords m dst w).read64 (p + 8#64) = m.read64 (p + 8#64) at h8
  change (writeWords m dst w).read64 (p + 16#64) = m.read64 (p + 16#64) at h16
  change (writeWords m dst w).read64 (p + 24#64) = m.read64 (p + 24#64) at h24
  change (writeWords m dst w).read64 (p + 32#64) = m.read64 (p + 32#64) at h32
  change (writeWords m dst w).read64 (p + 40#64) = m.read64 (p + 40#64) at h40
  let changed := writeWords m dst w
  change Words.mk (changed.read64 p) (changed.read64 (p + 8#64))
    (changed.read64 (p + 16#64)) (changed.read64 (p + 24#64))
    (changed.read64 (p + 32#64)) (changed.read64 (p + 40#64)) =
      Words.mk (m.read64 p) (m.read64 (p + 8#64)) (m.read64 (p + 16#64))
        (m.read64 (p + 24#64)) (m.read64 (p + 32#64)) (m.read64 (p + 40#64))
  change changed.read64 p = _ at zero
  change changed.read64 (p + 8#64) = _ at h8
  change changed.read64 (p + 16#64) = _ at h16
  change changed.read64 (p + 24#64) = _ at h24
  change changed.read64 (p + 32#64) = _ at h32
  change changed.read64 (p + 40#64) = _ at h40
  rw [zero, h8, h16, h24, h32, h40]

/-- The first coefficient store preserves the high coefficients of both operands.
    This covers equal bases and disjoint 96-byte operands through separate region proofs. -/
structure SecondCoefficient (s : Arm64.State) : Prop where
  input : Operands true {s with pc := s.pc + 132#64}
  leftOutside : ∀ j : Fin 48,
    48 ≤ (s.readReg64 .x1 + 48#64 + BitVec.ofNat 64 j.val - s.readReg64 .x0).toNat
  rightOutside : ∀ j : Fin 48,
    48 ≤ (s.readReg64 .x2 + 48#64 + BitVec.ofNat 64 j.val - s.readReg64 .x0).toNat
  poolOutside : ∀ j : Fin 48,
    48 ≤ (constantAddr false s + BitVec.ofNat 64 j.val - s.readReg64 .x0).toNat

def readCoefficients (m : Arm64.Memory) (p : Word) : Coefficients :=
  ⟨readWords m p, readWords m (p + 48#64)⟩


private theorem high_pool (s : Arm64.State) :
    constantAddr true {s with pc := s.pc + 132#64} = constantAddr false s := by
  simp only [constantAddr, BitVec.add_assoc]
  rfl

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem serial (s : Arm64.State) (live : s.status = .Running)
    (low : Operands false s) (high : SecondCoefficient s) :
    let output := s.readReg64 .x0
    let answer := addCoefficients (readCoefficients s.mem (s.readReg64 .x1))
      (readCoefficients s.mem (s.readReg64 .x2))
    let out := execute s
    out.mem = writeWords (writeWords s.mem output answer.c0) (output + 48#64) answer.c1 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status := by
  let mid := runDecoded (phase false) s
  let endBody := runDecoded (phase true) mid
  let a := readCoefficients s.mem (s.readReg64 .x1)
  let b := readCoefficients s.mem (s.readReg64 .x2)
  let answer := addCoefficients a b
  obtain ⟨lowMemory, lowStack, lowStatus⟩ := phase_effect false s low
  have midMemory : mid.mem = writeWords s.mem (s.readReg64 .x0) answer.c0 := by
    have zero : offset false = 0#64 := rfl
    simpa only [zero, BitVec.add_zero] using lowMemory
  obtain ⟨midDst, midLeft, midRight, midLink⟩ := phase_keeps_arguments false s
  have midPC : mid.pc = s.pc + 132#64 :=
    pc_after (phase false) s (by decide +kernel) (lowStatus.trans live)
  have poolAddr : constantAddr true mid = constantAddr false s := by
    rw [← high_pool]
    unfold constantAddr
    rw [midPC]
  have earlierLeft : readWords mid.mem (mid.readReg64 .x1 + offset true) = a.c1 := by
    rw [midLeft, midMemory]
    exact original_words _ _ _ _ high.leftOutside
  have earlierRight : readWords mid.mem (mid.readReg64 .x2 + offset true) = b.c1 := by
    rw [midRight, midMemory]
    exact original_words _ _ _ _ high.rightOutside
  have actualHigh : Operands true mid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [midLeft, midMemory]
      exact reads_after _ _ _ _ high.input.left
    · rw [midRight, midMemory]
      exact reads_after _ _ _ _ high.input.right
    · rw [poolAddr, midMemory]
      exact reads_after _ _ _ _ low.pool
    · rw [poolAddr, midMemory, original_words _ _ _ _ high.poolOutside]
      exact low.poolValue
    · rw [midDst, midMemory]
      exact writes_after _ _ _ _ high.input.output
    · exact earlierLeft.symm ▸ high.input.leftCanonical
    · exact earlierRight.symm ▸ high.input.rightCanonical
  obtain ⟨highMemory, highStack, highStatus⟩ := phase_effect true mid actualHigh
  have finalMemory : endBody.mem = writeWords (writeWords s.mem (s.readReg64 .x0) answer.c0)
      (s.readReg64 .x0 + 48#64) answer.c1 := by
    change endBody.mem = _
    rw [highMemory, earlierLeft, earlierRight, midMemory, midDst]
    try rfl
  have endLink := (phase_keeps_arguments true mid).2.2.2.trans midLink
  have returned (start : Arm64.State) :
      runDecoded [.ret .lr] start = {start with pc := start.readReg64 .lr} := by
    let step := Arm64.execInstWithSvc Arm64.noSyscalls (.ret .lr) start
    have singleton : runDecoded [.ret .lr] start = step := by simp only [runDecoded, step]
    rw [singleton]
    rfl
  simp only [execute, code, run_append]
  rw [returned]
  exact ⟨finalMemory, endLink, highStack.trans lowStack, highStatus.trans lowStatus⟩

end Crypto.BlsFp2Add.ARM64
