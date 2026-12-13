import Proofs.BlsPsi2.ARMScaleChild
import Proofs.BlsG2Neg.ARM64Serial
import Proofs.BlsG2Neg.ARM64Path

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords publicArgs)
open Crypto.BlsFp2Neg (negateCoefficients coefficients_reference)
open Crypto.BlsFp2NegStandard.ARM64 (readCoefficients Operands SecondCoefficient constantAddr offset)
open Crypto.BlsFp2Add.ARM64 (high_outside)
open Crypto.BlsG2Neg.ARM64 (writeCoordinate writeCoordinate_outside fp2_decodes)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame RegisterFrame)

namespace Neg
export Crypto.BlsFp2NegStandard.ARM64 (program fieldRegion modulusRegion)
end Neg

def negInput (s : State) : Region := Neg.fieldRegion (s.readReg64 .x0)
def negOutput (s : State) : Region := Neg.fieldRegion (s.readReg64 .x1)

structure NegEntry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  loaded : (Neg.program base).CodeLoaded s.mem
  inputValid : (negInput s).Valid
  outputValid : (negOutput s).Valid
  poolValid : (Neg.modulusRegion base).Valid
  apart : (negOutput s).Disjoint (negInput s)
  poolApart : (negOutput s).Disjoint (Neg.modulusRegion base)
  readInput : ∀ p, (negInput s).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (negOutput s).Contains p → s.mem.canWrite p 1 = true
  readPool : ∀ p, (Neg.modulusRegion base).Contains p → s.mem.canRead p 1 = true
  modulus : readWords s.mem (Neg.modulusRegion base).base = modulusWords
  canonical : (readCoefficients s.mem (s.readReg64 .x0)).canonical

def phaseCPU (s : State) (high : Bool) : State := s.setPC (s.pc+BitVec.ofNat 64 (BlsFp2NegStandard.ARM64.phaseStart high))

private theorem phase_pool {base : Address} {s : State} (ready : NegEntry base s) (high : Bool) :
    constantAddr high (phaseCPU s high) = (Neg.modulusRegion base).base := by
  cases high <;> simp [constantAddr,phaseCPU,State.setPC,Neg.modulusRegion,ready.pc,
    BlsFp2NegStandard.ARM64.phaseStart,BitVec.add_assoc] <;> rfl

private theorem phase_offset (high : Bool) :
    offset high = BitVec.ofNat 64 (if high then 48 else 0) := by cases high <;> rfl

private theorem phase_fits (high : Bool) (i : Fin 6) :
    (if high then 48 else 0)+8 * i.val+8 ≤ 96 := by
  have := i.isLt
  cases high <;> simp <;> omega

theorem operands {base : Address} {s : State} (ready : NegEntry base s) (high : Bool) :
    Operands high (phaseCPU s high) := by
  have table := phase_pool ready high
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    change s.mem.canRead (s.readReg64 .x0+offset high+BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [phase_offset,BitVec.add_assoc,← BitVec.ofNat_add, Nat.mul_comm i.val 8]
    exact caller_region_read _ _ ready.inputValid ready.readInput _ _ (phase_fits high i)
  · intro i
    rw [table]
    exact caller_region_read _ _ ready.poolValid ready.readPool _ _ (by have := i.isLt; change _ ≤ 48; omega)
  · rw [table]
    exact ready.modulus
  · intro i
    change s.mem.canWrite (s.readReg64 .x1+offset high+BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [phase_offset,BitVec.add_assoc,← BitVec.ofNat_add, Nat.mul_comm i.val 8]
    exact caller_region_write _ _ ready.outputValid ready.writeOutput _ _ (phase_fits high i)

theorem upper_operands {base : Address} {s : State} (ready : NegEntry base s) :
    SecondCoefficient s := by
  refine ⟨operands ready true, high_outside _ _ ready.outputValid ready.inputValid (.inr ready.apart),?_⟩
  intro i
  have start : phaseCPU s false = s := by simp [phaseCPU,BlsFp2NegStandard.ARM64.phaseStart,State.setPC]
  have table := phase_pool ready false
  rw [start] at table
  rw [table]
  apply caller_outside_delta (⟨s.readReg64 .x1,48⟩ : Region)
  · have h := ready.outputValid
    change (s.readReg64 .x1).toNat+96 ≤ 2^64 at h
    change (s.readReg64 .x1).toNat+48 ≤ 2^64
    omega
  · intro small
    apply ready.poolApart _
    refine ⟨?_,caller_region_contains_offset _ ready.poolValid _ i.isLt⟩
    change (s.readReg64 .x1).toNat ≤ _ ∧ _ < (s.readReg64 .x1).toNat+96
    change (s.readReg64 .x1).toNat ≤ _ ∧ _ < (s.readReg64 .x1).toNat+48 at small
    omega

structure Negated (s t : State) : Prop where
  memory : t.mem = writeCoordinate s.mem (s.readReg64 .x1)
    (negateCoefficients (readCoefficients s.mem (s.readReg64 .x0)))
  returns : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved : RegisterFrame nativeSaved s t
  outside : ∀ p, ¬(negOutput s).Contains p → t.mem.cells p = s.mem.cells p

attribute [local irreducible] BlsFp2NegStandard.ARM64.execute in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem neg_serial {base : Address} {s : State} (ready : NegEntry (negateAt base) s) :
    ∃ events, Crypto.Poly1305.ARM64.Replay (Neg.program (negateAt base)) s BlsFp2NegStandard.ARM64.code events
      (BlsFp2NegStandard.ARM64.execute s) ∧ Negated s (BlsFp2NegStandard.ARM64.execute s) := by
  have low := operands ready false
  have start : phaseCPU s false = s := by simp [phaseCPU,BlsFp2NegStandard.ARM64.phaseStart,State.setPC]
  rw [start] at low
  obtain ⟨memory,ret,sp,living,_⟩ := BlsFp2NegStandard.ARM64.serial s ready.live low (upper_operands ready)
  have pc : s.pc = negateAt base+BitVec.ofNat 64 0 := by simpa using ready.pc
  have active := living.trans ready.live
  have result : Negated s (BlsFp2NegStandard.ARM64.execute s) := by
    refine ⟨memory,ret,sp,active,?_,?_⟩
    · rw [BlsFp2NegStandard.ARM64.execute]
      exact decoded_register_frame nativeSaved _ _ (by decide +kernel)
    · intro p apart
      rw [memory]
      exact writeCoordinate_outside _ ready.outputValid apart
  have done : (runDecoded BlsFp2NegStandard.ARM64.code s).status = .Running := by
    simpa only [BlsFp2NegStandard.ARM64.execute] using active
  obtain ⟨events,path⟩ := fragment_replay fp2_decodes pc ready.loaded done
  exact ⟨events,by simpa only [BlsFp2NegStandard.ARM64.execute] using path,result⟩

theorem neg_paired {base : Address} {s t : State}
    (a : NegEntry (negateAt base) s) (b : NegEntry (negateAt base) t)
    (same : PublicRegisters (publicArgs false) s t) :
    ∃ events : List InstructionObservation, events.length = 60 ∧ Crypto.ARM64.Linked.LinkedExecution (imageAt base) s events (BlsFp2NegStandard.ARM64.execute s) ∧
      Negated s (BlsFp2NegStandard.ARM64.execute s) ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t events (BlsFp2NegStandard.ARM64.execute t) ∧
      Negated t (BlsFp2NegStandard.ARM64.execute t) := by
  obtain ⟨eventsA,runA,rA⟩ := neg_serial a
  obtain ⟨eventsB,runB,rB⟩ := neg_serial b
  have eq := BlsFp2NegStandard.ARM64.public_trace runA runB same
  rw [← eq] at runB
  have length : eventsA.length = 60 := by
    rw [runA.event_count]
    decide +kernel
  have localCode : BlsFp2NegStandard.ARM64.code.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  exact ⟨eventsA,length,embed_negation (replay_linked (routine := ()) runA localCode),rA,
    embed_negation (replay_linked (routine := ()) runB localCode),rB⟩

end Crypto.BlsPsi2.ARM64
