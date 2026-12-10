import Proofs.BlsG1Mul.RISCVStandardAmbientResult

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU MemorySchedule)
open Crypto.BlsG1Double (coordinates pointValue onCurve)
open EthLib.Cryptography.Bls (Fp G1)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem scheduled_pair (a b : CPU) {p q : G1 Fp}
    (ra : EntryResources a) (rb : EntryResources b)
    (pa : pointValue a.mem (a.reg 10#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 10#5) = coordinates q)
    (curveA : onCurve p) (curveB : onCurve q)
    (samePC : a.pc = b.pc) (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameResult : a.reg 12#5 = b.reg 12#5) (sameScalar : a.reg 11#5 = b.reg 11#5)
    (samePoint : a.reg 10#5 = b.reg 10#5)
    (envA : MemorySchedule (scopeAt a).protected)
    (envB : MemorySchedule (scopeAt b).protected) :
    ∃ outA outB events,
      Crypto.RISCV64.Linked.Scheduled (imagesAt a) envA 0 a events outA ∧
      Crypto.RISCV64.Linked.Scheduled (imagesAt b) envB 0 b events outB ∧
      AmbientResult a outA p ∧ AmbientResult b outB q := by
  obtain ⟨x,y,events,pathA,pathB,rightsA,rightsB,retA,retB,statusA,statusB,
    valueA,valueB,mathA,mathB,frameA,frameB,_⟩ :=
    ambient_entry_return_pair a b ra rb pa pb curveA curveB samePC sameSP sameResult sameScalar samePoint
  have pathB' : Crypto.RISCV64.Linked.Replay (imagesAt b) b events y := by
    simpa only [images_public a b samePC] using pathB
  obtain ⟨outA,runA,agreeA⟩ := ambient_schedule a x pathA rightsA envA
  obtain ⟨outB,runB,agreeB⟩ := ambient_schedule b y pathB' rightsB envB
  exact ⟨outA,outB,events,runA,runB,
    transport_result a x outA p ra agreeA retA statusA ⟨replay_platform a a x pathA ra.loaded 3#5 (Or.inl rfl),
      replay_platform a a x pathA ra.loaded 4#5 (Or.inr rfl)⟩ valueA mathA frameA,
    transport_result b y outB q rb agreeB retB statusB ⟨replay_platform b b y pathB' rb.loaded 3#5 (Or.inl rfl),
      replay_platform b b y pathB' rb.loaded 4#5 (Or.inr rfl)⟩ valueB mathB frameB⟩

#print axioms scheduled_pair
end Crypto.BlsG1Mul.Standard.RISCV64
