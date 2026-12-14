import Proofs.Secp256k1ModPow.ARMReplay

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

def loopTrace : Nat → Arm64.State → List InstructionObservation
  | 0, _ => []
  | n + 1, s => cycleTrace s ++ loopTrace n (cycle s)

theorem loopTrace_bound (n : Nat) (s : Arm64.State) : (loopTrace n s).length ≤ n * 470 := by
  induction n generalizing s with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.add_mul, Nat.one_mul]
    have current := cycle_length s
    have rest := ih (cycle s)
    omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6200000 in
theorem loop_replay {base : Word} (n : Nat) (s : Arm64.State) (fits : n ≤ 256)
    (ready : Ready s) (pc : s.pc = base + 96#64) (counter : s.readReg64 .x22 = BitVec.ofNat 64 (n - 1))
    (live : s.status = .Running) (wrap : (imageAt base .exponentiate).CodeLoaded s.mem)
    (mul : (imageAt base .multiply).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (loopTrace n s) (runRounds n s) := by
  induction n generalizing s with
  | zero => exact .nil _ live
  | succ n recur =>
    let i : Fin 256 := ⟨n, by omega⟩
    let next := cycle s
    have hit : LinkedExecution (imageAt base) s (cycleTrace s) next := cycle_replay s i ready pc counter live wrap mul
    have did : CycleResult s next i := cycle_effect s i ready counter
    have nextLive : next.status = .Running := did.status.trans live
    change LinkedExecution (imageAt base) s (cycleTrace s ++ loopTrace n next) (runRounds n next)
    by_cases final : n = 0
    · subst n
      simpa only [loopTrace, runRounds, List.append_nil] using hit
    · have stepPC : next.pc = base + 96#64 := by
        have p := did.pc
        change next.pc = (if n = 0 then s.pc + 88#64 else s.pc) at p
        rw [p, if_neg final, pc]
      have index : next.readReg64 .x22 = BitVec.ofNat 64 (n - 1) :=
        did.index.trans (successor_index n (by omega))
      have tail := recur next (by omega) did.ready stepPC index nextLive (hit.keeps_code wrap) (hit.keeps_code mul)
      exact hit.append tail

end Crypto.Secp256k1.ModPow.ARM64
