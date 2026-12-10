import Proofs.BlsG1Mul.ARMStandardFunctionalTrace
import Proofs.BlsG1Mul.ARMStandardPlatform

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Cryptography.Bls (Fp G1)

theorem scheduled_pair {base : Word} {s t : State} (same : SamePublic s t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    (memS : EntryMemory base s) (memT : EntryMemory base t) (codeS : EntryCode base s) (codeT : EntryCode base t)
    (canonicalS : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0)))
    (canonicalT : BlsG1Neg.Valid (readPoint t.mem (t.readReg64 .x0)))
    (curveS : BlsG1Double.onCurve (inputPoint s)) (curveT : BlsG1Double.onCurve (inputPoint t))
    (scopeS scopeT : BorrowScope) (permS : ScopedPermissions scopeS s.mem) (permT : ScopedPermissions scopeT t.mem)
    (envS : BorrowEnvironment scopeS (fun _ => True)) (envT : BorrowEnvironment scopeT (fun _ => True))
    (originS originT : State)
    (originCpuS : CPUProjection s = CPUProjection originS)
    (originCpuT : CPUProjection t = CPUProjection originT)
    (originCellsS : SameCellsOn scopeS.protected s.mem originS.mem)
    (originCellsT : SameCellsOn scopeT.protected t.mem originT.mem)
    (outS : ∀ p, (entryOutput s).Contains p → scopeS.protected p)
    (outT : ∀ p, (entryOutput t).Contains p → scopeT.protected p) :
    ∃ a b actualA actualB events,
      LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) envS 0 originS events actualA ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) envT 0 originT events actualB ∧
      events.length = stepsBound ∧
      CPUProjection a = CPUProjection actualA ∧ CPUProjection b = CPUProjection actualB ∧
      SameCellsOn scopeS.protected a.mem actualA.mem ∧ SameCellsOn scopeT.protected b.mem actualB.mem ∧
      pointValue actualA.mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue s) (inputPoint s)) ∧
      pointValue actualB.mem (t.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue t) (inputPoint t)) ∧
      G1.projectiveEq (decode (readPoint actualA.mem (s.readReg64 .x2))) (G1.mulNat (inputPoint s) (scalarValue s)) = true ∧
      G1.projectiveEq (decode (readPoint actualB.mem (t.readReg64 .x2))) (G1.mulNat (inputPoint t) (scalarValue t)) = true ∧
      Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister s actualA ∧
      Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister t actualB ∧
      BlsG1Double.ARM64.ReturnFacts s actualA ∧ BlsG1Double.ARM64.ReturnFacts t actualB ∧
      actualA.readReg64 .x0 = 0#64 ∧ actualB.readReg64 .x0 = 0#64 ∧
      (∀ v, scopeS.protected v → ¬(outerStack s).Contains v → ¬(entryOutput s).Contains v → actualA.mem.cells v = s.mem.cells v) ∧
      (∀ v, scopeT.protected v → ¬(outerStack t).Contains v → ¬(entryOutput t).Contains v → actualB.mem.cells v = t.mem.cells v) := by
  obtain ⟨a,b,events,pathA,pathB,count,valueA,valueB,projA,projB,retA,retB,statusA,statusB,frameA,frameB⟩ :=
    functional_trace_ethlib same pcS pcT loadedS loadedT liveS liveT alignS alignT memS memT codeS codeT canonicalS canonicalT curveS curveT
  obtain ⟨actualA,runA,cpuA,cellsA⟩ := (generic_path pathA).scheduled envS permS 0 originS originCpuS originCellsS
  obtain ⟨actualB,runB,cpuB,cellsB⟩ := (generic_path pathB).scheduled envT permT 0 originT originCpuT originCellsT
  have agreeA := BlsG1Add.Standard.ARM64.point_agrees a.mem actualA.mem (s.readReg64 .x2) memS.outputValid
    (fun p hit => cellsA p (outS p hit))
  have agreeB := BlsG1Add.Standard.ARM64.point_agrees b.mem actualB.mem (t.readReg64 .x2) memT.outputValid
    (fun p hit => cellsB p (outT p hit))
  have actualValueA := agreeA.symm.trans valueA
  have actualValueB := agreeB.symm.trans valueB
  have decodedA := (Crypto.BlsG1Mul.decoded_point actualValueA).2
  have decodedB := (Crypto.BlsG1Mul.decoded_point actualValueB).2
  have boundA : scalarValue s < 2^256 := (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.readReg64 .x1)).value_lt
  have boundB : scalarValue t < 2^256 := (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (t.readReg64 .x1)).value_lt
  have actualProjA := Crypto.BlsG1Mul.reference_projective_all (scalarValue s) (inputPoint s) boundA curveS
  have actualProjB := Crypto.BlsG1Mul.reference_projective_all (scalarValue t) (inputPoint t) boundB curveT
  have readA (reg : Arm64.Reg) : actualA.readReg64 reg = a.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 reg) cpuA).symm
  have readB (reg : Arm64.Reg) : actualB.readReg64 reg = b.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 reg) cpuB).symm
  have platformA := family_platform pathA
  have platformB := family_platform pathB
  have actualPlatformA : Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister s actualA := ⟨
    fun r held => (readA _).trans (platformA.regs r held),
    (congrArg State.vregs cpuA).symm.trans platformA.vectors,
    (congrArg State.fpsr cpuA).symm.trans platformA.fpsr,
    (congrArg State.tpidrEl0 cpuA).symm.trans platformA.threadPointer⟩
  have actualPlatformB : Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister t actualB := ⟨
    fun r held => (readB _).trans (platformB.regs r held),
    (congrArg State.vregs cpuB).symm.trans platformB.vectors,
    (congrArg State.fpsr cpuB).symm.trans platformB.fpsr,
    (congrArg State.tpidrEl0 cpuB).symm.trans platformB.threadPointer⟩
  have actualRetA : BlsG1Double.ARM64.ReturnFacts s actualA := ⟨
    (congrArg State.pc cpuA).symm.trans retA.returns, (congrArg State.sp cpuA).symm.trans retA.stack,
    (congrArg State.status cpuA).symm.trans retA.live, fun i => (readA _).trans (retA.saved i)⟩
  have actualRetB : BlsG1Double.ARM64.ReturnFacts t actualB := ⟨
    (congrArg State.pc cpuB).symm.trans retB.returns, (congrArg State.sp cpuB).symm.trans retB.stack,
    (congrArg State.status cpuB).symm.trans retB.live, fun i => (readB _).trans (retB.saved i)⟩
  refine ⟨a,b,actualA,actualB,events,pathA,pathB,runA,runB,count,cpuA,cpuB,cellsA,cellsB,actualValueA,actualValueB,?_,?_,actualPlatformA,actualPlatformB,actualRetA,actualRetB,
    (readA .x0).trans statusA,(readB .x0).trans statusB,?_,?_⟩
  · rw [decodedA]; exact actualProjA
  · rw [decodedB]; exact actualProjB
  · intro v held stack output; exact (cellsA v held).symm.trans (frameA v stack output)
  · intro v held stack output; exact (cellsB v held).symm.trans (frameB v stack output)

#print axioms scheduled_pair
end Crypto.BlsG1Mul.ARM64.Standard
