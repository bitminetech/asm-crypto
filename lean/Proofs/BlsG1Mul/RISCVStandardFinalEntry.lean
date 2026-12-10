import Proofs.BlsG1Mul.RISCVStandardCallEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def finalEntry (s : CPU) := execute finalCall (execute finalArgs s)

theorem final_entry (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 194#64) :
    ∃ events, Replay (imagesAt entry) s events (finalEntry s) ∧
      (finalEntry s).pc = addBase entry.pc ∧
      (finalEntry s).reg 1#5 = entry.pc + 204#64 ∧
      (finalEntry s).reg 2#5 = s.reg 2#5 ∧
      (finalEntry s).reg 10#5 = s.reg 2#5 ∧
      (finalEntry s).reg 11#5 = s.reg 21#5 ∧
      (finalEntry s).reg 12#5 = s.reg 9#5 ∧
      (finalEntry s).mem = s.mem := by
  let a := execute finalArgs s
  have setup := final_setup_replay entry s loaded executable pc
  have eff := final_effect s
  have atCall : a.pc = entry.pc + BitVec.ofNat 64 200 := by
    rw [eff.2.2.2.2.2, pc, BitVec.add_assoc]
    rfl
  have checked := (calls_checked entry).2.2
  rw [calls_exact.2.2] at checked
  have call := call_replay entry a Crypto.BlsG1MulProfileImage.riscvAddDelta 200 checked
    (setup.keeps_code loaded) (setup.keeps_exec executable) atCall
  have state := call_effect a entry.pc Crypto.BlsG1MulProfileImage.riscvAddDelta 200 atCall
  refine ⟨observations finalArgs s ++ observations [linkedCall Crypto.BlsG1MulProfileImage.riscvAddDelta 200] a,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Replay (imagesAt entry) s _ (execute finalCall a)
    rw [calls_exact.2.2]
    exact setup.append call
  · change (execute finalCall a).pc = _
    rw [calls_exact.2.2]
    exact state.1
  · change (execute finalCall a).reg 1#5 = _
    rw [calls_exact.2.2]
    exact state.2.1
  · change (execute finalCall a).reg 2#5 = _
    rw [calls_exact.2.2, state.2.2.1]
    exact eff.2.2.2.1
  · change (execute finalCall a).reg 10#5 = _
    rw [calls_exact.2.2, state.2.2.2.1]
    exact eff.1
  · change (execute finalCall a).reg 11#5 = _
    rw [calls_exact.2.2, state.2.2.2.2.1]
    exact eff.2.1
  · change (execute finalCall a).reg 12#5 = _
    rw [calls_exact.2.2, state.2.2.2.2.2.1]
    exact eff.2.2.1
  · change (execute finalCall a).mem = _
    rw [calls_exact.2.2, state.2.2.2.2.2.2]
    exact eff.2.2.2.2.1

#print axioms final_entry
end Crypto.BlsG1Mul.Standard.RISCV64
