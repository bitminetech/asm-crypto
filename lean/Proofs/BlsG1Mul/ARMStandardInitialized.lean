import Proofs.BlsG1Mul.ARMStandardEntryInfinity
import Proofs.BlsG1Mul.ARMStandardCounterInit
import Proofs.BlsG1Mul.ARMStandardBody

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

theorem initialized_body {base : Word} {s : State} {p : G1 Fp} {k : Nat}
    (pc : s.pc = base+44#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (doubleCode : DoubleCode base s)
    (addCode : AddCode base s) (res : SelectionResources s) (output : OutputResources base s)
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (scalar : (readLimbs s.mem (s.readReg64 .x22)).value = k) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem (s.readReg64 .x19) = coordinates (Crypto.BlsG1Mul.reference k p) ∧
      out.sp = s.sp ∧ out.pc = base+420#64 ∧ out.status = .Running ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧
      ∀ a, ¬(activeStack s).Contains a → ¬(outputRegion s).Contains a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨evI,pathI,zero,stackI,pcI,liveI,regs,workI,addI,frameI⟩ := entry_infinity_ready pc loaded live work addCode
  let mid := entryInitZ s
  change mid.sp = s.sp at stackI
  have r19I : mid.readReg64 .x19 = s.readReg64 .x19 := regs.regs 19#5 (by decide)
  have r20I : mid.readReg64 .x20 = s.readReg64 .x20 := regs.regs 20#5 (by decide)
  have r22I : mid.readReg64 .x22 = s.readReg64 .x22 := regs.regs 22#5 (by decide)
  have outsideI (a : Word) (away : ¬(activeStack s).Contains a) : mid.mem.cells a = s.mem.cells a := by
    apply frameI a; intro hit; apply away; rw [acc_slice] at hit
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) a hit
  have doubleI := double_code_after pathI stackI outsideI doubleCode
  have resI := res.after pathI stackI r20I r22I
  have outputI := output.after pathI stackI r19I
  have originalI : pointValue mid.mem (mid.readReg64 .x20) = coordinates p := by
    rw [r20I,input_point_stable res outsideI]; exact original
  have scalarI : (readLimbs mid.mem (mid.readReg64 .x22)).value = k := by
    rw [r22I,input_scalar_stable res outsideI]; exact scalar
  let ready := counterSet mid
  have counter := counter_effect mid
  have pathC := counter_replay pcI (pathI.keeps_code loaded) liveI
  have nextPC : ready.pc = base+136#64 := by rw [counter.1,pcI,BitVec.add_assoc]; rfl
  have liveC : ready.status = .Running := counter.2.2.1.trans liveI
  have outsideC (a : Word) (_ : ¬(activeStack mid).Contains a) : ready.mem.cells a = mid.mem.cells a := by rw [counter.2.2.2.1]
  have workC := workI.after pathC counter.2.1
  have doubleC := double_code_after pathC counter.2.1 outsideC doubleI
  have addC := add_code_after pathC counter.2.1 outsideC addI
  have resC := resI.after pathC counter.2.1 counter.2.2.2.2.2.2.1 counter.2.2.2.2.2.2.2
  have outputC := outputI.after pathC counter.2.1 counter.2.2.2.2.2.1
  have originalC : pointValue ready.mem (ready.readReg64 .x20) = coordinates p := by
    rw [counter.2.2.2.2.2.2.1,counter.2.2.2.1]; exact originalI
  have scalarC : (readLimbs ready.mem (ready.readReg64 .x22)).value = k := by
    rw [counter.2.2.2.2.2.2.2,counter.2.2.2.1]; exact scalarI
  have point : pointValue ready.mem ready.sp = coordinates (G1.zero : G1 Fp) := by
    rw [counter.2.1,counter.2.2.2.1,stackI]; exact zero
  obtain ⟨out,evB,pathB,value,stackB,pcB,liveB,r19B,r20B,r22B,frameB⟩ :=
    body nextPC ((pathI.append pathC).keeps_code loaded) liveC counter.2.2.2.2.1
      workC doubleC addC resC outputC point originalC scalarC
  have stack : ready.sp = s.sp := counter.2.1.trans stackI
  have r19 : ready.readReg64 .x19 = s.readReg64 .x19 := counter.2.2.2.2.2.1.trans r19I
  have r20 : ready.readReg64 .x20 = s.readReg64 .x20 := counter.2.2.2.2.2.2.1.trans r20I
  have r22 : ready.readReg64 .x22 = s.readReg64 .x22 := counter.2.2.2.2.2.2.2.trans r22I
  have outside (a : Word) (awayStack : ¬(activeStack s).Contains a)
      (awayOut : ¬(outputRegion s).Contains a) : out.mem.cells a = s.mem.cells a := by
    have region : activeStack ready = activeStack s := by simp [activeStack,stack]
    have target : outputRegion ready = outputRegion s := by simp [outputRegion,r19]
    exact (frameB a (by rwa [region]) (by rwa [target])).trans ((outsideC a (by simpa [activeStack,stackI] using awayStack)).trans (outsideI a awayStack))
  refine ⟨out,(evI++decodedEvents counterCode mid)++evB,(pathI.append pathC).append pathB,?_,stackB.trans stack,
    pcB,liveB,r19B.trans r19,r20B.trans r20,r22B.trans r22,outside⟩
  rw [r19] at value; exact value

#print axioms initialized_body
end Crypto.BlsG1Mul.ARM64.Standard
