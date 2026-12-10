import Proofs.BlsG1Mul.RISCVStandardCallPublic

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem add_entry_exact (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 178#64) :
    Replay (imagesAt entry) s
      (observations addArgs s ++ observations [linkedCall Crypto.BlsG1MulProfileImage.riscvAddDelta 184] (execute addArgs s)) (addEntry s) ∧
      (addEntry s).pc = addBase entry.pc ∧
      (addEntry s).reg 1#5 = entry.pc + 188#64 ∧
      (addEntry s).reg 2#5 = s.reg 2#5 ∧
      (addEntry s).reg 10#5 = s.reg 2#5 + 288#64 ∧
      (addEntry s).reg 11#5 = s.reg 2#5 + 144#64 ∧
      (addEntry s).reg 12#5 = s.reg 2#5 ∧
      (addEntry s).mem = s.mem := by
  let a := execute addArgs s
  have setup := add_setup_replay entry s loaded executable pc
  have eff := add_effect s
  have atCall : a.pc = entry.pc + BitVec.ofNat 64 184 := by
    rw [eff.2.2.2.2.2, pc, BitVec.add_assoc]
    rfl
  have checked := (calls_checked entry).2.1
  rw [calls_exact.2.1] at checked
  have call := call_replay entry a Crypto.BlsG1MulProfileImage.riscvAddDelta 184 checked
    (setup.keeps_code loaded) (setup.keeps_exec executable) atCall
  have state := call_effect a entry.pc Crypto.BlsG1MulProfileImage.riscvAddDelta 184 atCall
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Replay (imagesAt entry) s _ (execute addCall a)
    rw [calls_exact.2.1]
    exact setup.append call
  · change (execute addCall a).pc = _
    rw [calls_exact.2.1]
    exact state.1
  · change (execute addCall a).reg 1#5 = _
    rw [calls_exact.2.1]
    exact state.2.1
  · change (execute addCall a).reg 2#5 = _
    rw [calls_exact.2.1, state.2.2.1]
    exact eff.2.2.2.1
  · change (execute addCall a).reg 10#5 = _
    rw [calls_exact.2.1, state.2.2.2.1]
    exact eff.1
  · change (execute addCall a).reg 11#5 = _
    rw [calls_exact.2.1, state.2.2.2.2.1]
    exact eff.2.1
  · change (execute addCall a).reg 12#5 = _
    rw [calls_exact.2.1, state.2.2.2.2.2.1]
    exact eff.2.2.1
  · change (execute addCall a).mem = _
    rw [calls_exact.2.1, state.2.2.2.2.2.2]
    exact eff.2.2.2.2.1

#print axioms add_entry_exact
end Crypto.BlsG1Mul.Standard.RISCV64
