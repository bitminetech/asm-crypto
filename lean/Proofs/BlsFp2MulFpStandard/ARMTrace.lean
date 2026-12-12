import Proofs.BlsFp2MulFpStandard.ARMTraceMid

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public replay_public_after_transfer call_observation_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem paired_trace {base : Word} {a b : Call base} (l : Routes a) (r : Routes b)
    (same : PublicRegisters publicEntry a.cpu b.cpu) : l.observations = r.observations := by
  have lEntry := entered_fields a.cpu
  have rEntry := entered_fields b.cpu
  have entry : l.prologue = r.prologue ∧
      PublicRegisters [19#5, 20#5, 21#5] (entered a.cpu) (entered b.cpu) := by
    refine ⟨entry_public l.entryReplay r.entryReplay same, ?_⟩
    refine ⟨lEntry.2.2.2.1.trans ((congrArg (· + 28#64) same.pc).trans rEntry.2.2.2.1.symm),
      congrArg (· - 48#64) same.stack, ?_⟩
    intro reg held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with h | h | h <;> subst reg
    · exact lEntry.2.2.2.2.2.2.2.1.trans ((same.values 0#5 (by decide)).trans rEntry.2.2.2.2.2.2.2.1.symm)
    · exact lEntry.2.2.2.2.2.2.2.2.1.trans ((same.values 1#5 (by decide)).trans rEntry.2.2.2.2.2.2.2.2.1.symm)
    · exact lEntry.2.2.2.2.2.2.2.2.2.trans ((same.values 2#5 (by decide)).trans rEntry.2.2.2.2.2.2.2.2.2.symm)
  have lowerBranch := call_observation_public
    (BitVec.ofInt 64 (Image.arm64MulDelta - 28)) entry.2.pc entry.2.stack
  have low := Crypto.BlsFpMul.ARM64.StandardPublic.public_trace l.lowReplay r.lowReplay
    (leaf_public l.lowReady r.lowReady same
      ((invoke_sp false base (entered a.cpu)).trans
        (entry.2.stack.trans (invoke_sp false base (entered b.cpu)).symm))
      ((invoke_link (entered a.cpu) base false).trans (invoke_link (entered b.cpu) base false).symm))
  have midSame := mid_public base l r entry.2
  have mid : l.middle = r.middle ∧
      PublicRegisters [19#5, 20#5, 21#5]
        (setUpper (finishChild (startLow base a.cpu))) (setUpper (finishChild (startLow base b.cpu))) :=
    replay_public l.middleReplay r.middleReplay midSame (fun h => by contradiction) (by decide +kernel)
  have upperBranch := call_observation_public
    (BitVec.ofInt 64 (Image.arm64MulDelta - 44)) mid.2.pc mid.2.stack
  let upperA := setUpper (finishChild (startLow base a.cpu))
  let upperB := setUpper (finishChild (startLow base b.cpu))
  have highStack : (startHigh base a.cpu).sp = (startHigh base b.cpu).sp :=
    (invoke_sp true base upperA).trans (mid.2.stack.trans (invoke_sp true base upperB).symm)
  have high := Crypto.BlsFpMul.ARM64.StandardPublic.public_trace l.highReplay r.highReplay
    (leaf_public l.highReady r.highReady same highStack
      ((invoke_link upperA base true).trans (invoke_link upperB base true).symm))
  obtain ⟨_, finalL⟩ := child_effect l.highReady
  obtain ⟨_, finalR⟩ := child_effect r.highReady
  have pc : (finishChild (startHigh base a.cpu)).pc = (finishChild (startHigh base b.cpu)).pc :=
    finalL.pc.trans ((invoke_link upperA base true).trans ((invoke_link upperB base true).symm.trans finalR.pc.symm))
  have stack := finalL.stack.trans (highStack.trans finalR.stack.symm)
  have ret : (finish base a.cpu).pc = (finish base b.cpu).pc :=
    (result_state a l.lowReady l.highReady).2.1.trans
      ((same.values 30#5 (by decide)).trans (result_state b r.lowReady r.highReady).2.1.symm)
  have tail := exit_public l.exitReplay r.exitReplay pc stack ret
  have firstPart := congrArg₂ List.append entry.1 (congrArg (fun x => [x]) lowerBranch)
  have lower := congrArg₂ List.append firstPart low
  have middle := congrArg₂ List.append lower mid.1
  have upper := congrArg₂ List.append middle (congrArg (fun x => [x]) upperBranch)
  exact congrArg₂ List.append (congrArg₂ List.append upper high) tail

end Crypto.BlsFp2MulFpStandard.ARM64
