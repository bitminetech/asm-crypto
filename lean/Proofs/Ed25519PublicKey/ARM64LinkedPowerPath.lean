import Proofs.Ed25519PublicKey.ARM64PowerExecution
import Proofs.Ed25519PublicKey.ARM64LinkedPointPath

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i seen
  simp [linkedInstruction, List.all_eq_true.mp forms i seen]

private theorem localBranch (delta : Word) : ([Arm64.Instr.bl delta] : List Arm64.Instr).all linkedInstruction = true := by
  simp [linkedInstruction, linkedControl]

theorem PowerPath.linked {base s t} (native : PowerPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, p, forms⟩ := native
  exact LinkedPath.from p (localLinked forms)

theorem PowerMulPath.linked {base s t} (native : PowerMulPath base s t) : LinkedPath s t := by
  obtain ⟨_, p⟩ := native
  exact LinkedPath.from p (by decide +kernel)

theorem PowerProbeExecution.linked {base s} (native : PowerProbeExecution base s) :
    LinkedPath s (powerChosen s) := by
  obtain ⟨_, load⟩ := native.load
  exact (LinkedPath.from load (by decide +kernel)).trans ((LinkedPath.from native.shift (by decide +kernel)).trans
    (LinkedPath.from native.branch (by decide +kernel)))

set_option maxRecDepth 8192 in
theorem PowerRoundExecution.linked {base s} (native : PowerRoundExecution base s) : LinkedPath s (powerRound base s) := by
  have before := native.preSquare.linked.trans ((LinkedPath.from native.squareLink (localBranch _)).trans
    (native.square.linked.trans native.probe.linked))
  have join : LinkedPath s (powerRoundSelected base s) := by
    by_cases branch : (powerChosen (squared s)).pc = base + 104#64
    · rw [powerRoundSelected, if_pos branch]
      obtain ⟨next, call, body⟩ := native.product branch
      exact before.trans (next.linked.trans ((LinkedPath.from call (localBranch _)).trans body.linked))
    · rw [powerRoundSelected, if_neg branch]
      exact before
  exact join.trans native.latch.linked

attribute [local irreducible] powerPrefix

set_option maxRecDepth 8192 in
theorem PowerExecution.linkedPrefix {base s} (native : PowerExecution base s) :
    ∀ n ≤ 255, LinkedPath s (powerPrefix base s n) := by
  intro n bound
  induction n with
  | zero =>
    rw [powerPrefix]
    exact native.enter.linked
  | succ n ih =>
    rw [powerPrefix]
    exact (ih (by omega)).trans (native.rounds ⟨n, by omega⟩).linked

theorem PowerExecution.linked {base s} (native : PowerExecution base s) : LinkedPath s (powerReturned base s) :=
  (native.linkedPrefix 255 (by decide)).trans native.ret.linked

end Crypto.Ed25519.PublicKey.ARM64
