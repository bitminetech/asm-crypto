import Proofs.BlsG1Mul.RISCVStandardAmbientScheduledPair

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU MemorySchedule memoryEvent)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64.SailPort
open Crypto.BlsG1Double (coordinates pointValue onCurve)
open EthLib.Cryptography.Bls (Fp G1)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem sail_pair (a b : CPU) {p q : G1 Fp}
    (ra : EntryResources a) (rb : EntryResources b)
    (pa : pointValue a.mem (a.reg 10#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 10#5) = coordinates q)
    (curveA : onCurve p) (curveB : onCurve q)
    (samePC : a.pc = b.pc) (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameResult : a.reg 12#5 = b.reg 12#5) (sameScalar : a.reg 11#5 = b.reg 11#5)
    (samePoint : a.reg 10#5 = b.reg 10#5)
    (envA : MemorySchedule (scopeAt a).protected)
    (envB : MemorySchedule (scopeAt b).protected)
    (placeA : ∀ r : Image, ChunkCodePlacement ((imagesAt a).bytes r) ((imagesAt a).address r) a.mem)
    (placeB : ∀ r : Image, ChunkCodePlacement ((imagesAt b).bytes r) ((imagesAt b).address r) b.mem)
    (dataA : ∀ x, (scopeAt a).protected x → RAMWindow x 1)
    (dataB : ∀ x, (scopeAt b).protected x → RAMWindow x 1)
    (mA mB : Machine) (boardA : ScalarBoard mA) (boardB : ScalarBoard mB)
    (viewA : StateAgrees mA a) (viewB : StateAgrees mB b) :
    ∃ outA outB actualA actualB events,
      SailRun envA 0 mA a events actualA outA ∧ SailRun envB 0 mB b events actualB outB ∧
      StateAgrees actualA outA ∧ StateAgrees actualB outB ∧
      SystemRegistersAgree mA actualA ∧ SystemRegistersAgree mB actualB ∧
      AmbientResult a outA p ∧ AmbientResult b outB q ∧ events.length = traceCount ∧
      (∀ e ∈ events, ∀ t ∈ e, CallAccess (scopeAt a) (memoryEvent t)) ∧
      (∀ e ∈ events, ∀ t ∈ e, CallAccess (scopeAt b) (memoryEvent t)) := by
  obtain ⟨x,y,events,pathA,pathB,rightsA,rightsB,retA,retB,statusA,statusB,
    valueA,valueB,mathA,mathB,frameA,frameB,len⟩ :=
    ambient_entry_return_pair a b ra rb pa pb curveA curveB samePC sameSP sameResult sameScalar samePoint
  have pathB' : Crypto.RISCV64.Linked.Replay (imagesAt b) b events y := by
    simpa only [images_public a b samePC] using pathB
  obtain ⟨outA,actualA,_,agreeA,runA,viewA',sysA⟩ :=
    ambient_sail_schedule a x pathA rightsA ra.loaded placeA dataA envA boardA viewA
  obtain ⟨outB,actualB,_,agreeB,runB,viewB',sysB⟩ :=
    ambient_sail_schedule b y pathB' rightsB rb.loaded placeB dataB envB boardB viewB
  exact ⟨outA,outB,actualA,actualB,events,runA,runB,viewA',viewB',sysA,sysB,
    transport_result a x outA p ra agreeA retA statusA ⟨replay_platform a a x pathA ra.loaded 3#5 (Or.inl rfl),
      replay_platform a a x pathA ra.loaded 4#5 (Or.inr rfl)⟩ valueA mathA frameA,
    transport_result b y outB q rb agreeB retB statusB ⟨replay_platform b b y pathB' rb.loaded 3#5 (Or.inl rfl),
      replay_platform b b y pathB' rb.loaded 4#5 (Or.inr rfl)⟩ valueB mathB frameB,len,rightsA,rightsB⟩

#print axioms sail_pair
end Crypto.BlsG1Mul.Standard.RISCV64
