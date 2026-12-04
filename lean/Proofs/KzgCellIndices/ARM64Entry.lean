import Proofs.KzgCellIndices.ARM64Native
import Proofs.KzgCellIndices.ARM64Frame

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Address)
open Crypto.Reference.KzgCellIndices
open Crypto.Poly1305.ARM64 (Replay fragment_replay localInstruction)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

theorem native {base : Address} (s : Arm64.State) (n : Nat)
    (pc : s.pc = base) (fits : n < 2 ^ 64) (count : s.readReg64 .x1 = BitVec.ofNat 64 n)
    (imageLoaded : (image base).CodeLoaded s.mem) (running : s.status = .Running)
    (reads : ∀ j < n, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true) :
    let indices := inputs s.mem.read64 (s.readReg64 .x0) n
    let output := runDecoded (invocationCode indices) s
    ∃ events, Replay (image base) s (invocationCode indices) events output ∧
      Outcome s output (check indices) ∧ RegisterFrame nativeSaved s output := by
  let after := execute guardEmpty s
  have afterState := guard_effect s
  have done : after.status = .Running := by rw [show after = _ from afterState]; exact running
  obtain ⟨_, front⟩ := fragment_replay fragments_checked.1 (by simpa using pc) imageLoaded done
  have afterReg (r : Arm64.Reg) : after.readReg64 r = s.readReg64 r := by
    rw [show after = _ from afterState]
    cases s; cases r <;> rfl
  have afterMem : after.mem = s.mem := by rw [show after = _ from afterState]; rfl
  have afterPC : after.pc = base + (if n = 0 then 24 else 4) := by
    rw [show after = _ from afterState]
    change s.pc + (if s.readReg64 .x1 = 0#64 then 24 else 4) = _
    rw [pc, count]
    by_cases empty : n = 0
    · subst n; rfl
    · have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro atZero
        have small := congrArg BitVec.toNat atZero
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_zero] at small
        exact empty small
      simp [nz, empty]
  have afterLoaded : (image base).CodeLoaded after.mem := by rwa [afterMem]
  have afterCount : after.readReg64 .x1 = BitVec.ofNat 64 n := (afterReg _).trans count
  have afterReads : ∀ j < n, after.mem.canRead (after.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true := by
    simpa only [afterMem, afterReg] using reads
  obtain ⟨_, replay⟩ := scan_replay n after afterPC fits afterCount afterLoaded done afterReads
  have effect := scan_outcome n after fits afterCount afterReads
  have sameInputs : inputs after.mem.read64 (after.readReg64 .x0) n =
      inputs s.mem.read64 (s.readReg64 .x0) n := by rw [afterMem, afterReg]
  simp only [sameInputs] at replay effect
  let indices := inputs s.mem.read64 (s.readReg64 .x0) n
  have firstRegs : RegisterFrame nativeSaved s after :=
    decoded_register_frame nativeSaved [guardEmpty] s (by decide +kernel)
  have finalRegs := firstRegs.trans (scan_frame indices after)
  have sp : after.sp = s.sp := by rw [show after = _ from afterState]; rfl
  exact ⟨_, front.append replay,
    ⟨effect.value, effect.returnTo.trans (afterReg _), effect.memory.trans afterMem,
      effect.stack.trans sp, effect.running.trans (done.trans running.symm)⟩, finalRegs⟩

end Crypto.KzgCellIndices.ARM64
