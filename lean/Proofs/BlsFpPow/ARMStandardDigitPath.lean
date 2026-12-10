import Proofs.BlsFpPow.ARMStandardLinked
import Proofs.BlsFpPow.ARMScan

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

inductive DigitSite where
  | scan | round

def DigitSite.offset : DigitSite → Nat
  | .scan => 152
  | .round => 344

def DigitSite.test : DigitSite → Instr
  | .scan => scanTest
  | .round => .bCond .EQ 64#64

def DigitSite.next (site : DigitSite) (value : Nat) : Nat :=
  match site with
  | .scan => if value = 0 then 176 else 224
  | .round => if value = 0 then 428 else 368

private theorem shift_holds (s : State) :
    (execute shiftWord s).status = s.status ∧ (execute shiftWord s).pc = s.pc + 4#64 := by
  constructor <;> rfl

private theorem test_holds (site : DigitSite) (s : State) :
    (execute site.test s).status = s.status := by
  cases site <;> simp only [DigitSite.test, scanTest, execute, execInstWithSvc] <;>
    split <;> rfl

private theorem shifted_loaded (base : Word) (s : State)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    (imageAt base .wrapper).CodeLoaded (execute shiftWord s).mem := by
  have pure : PureOperation shiftWord := PureOperation.variableShiftRight64 .x10 .x10 .x11
  rw [pure.keepsMemory]
  exact loaded

private theorem wrapper_step {base : Word} {s : State} {off : Nat} {op : Instr}
    (admitted : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have declared := wrapper_fetch pc fits decoded
  exact LinkedExecution.step (routine := Image.wrapper) admitted live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ next)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5500000 in
theorem DigitSite.path_observed (site : DigitSite) {base : Word} {s : State} (e : Nat) (i : Fin 96)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (exponentAddress s i.val) 8 = true)
    (word : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16)) :
    let inspected := runDecoded inspect s
    let out := execute site.test inspected
    LinkedExecution (imageAt base) s (decodedEvents (inspect ++ [site.test]) s) out ∧
      Inspected s inspected (digit e i.val) ∧
      out.pc = base + BitVec.ofNat 64 (site.next (digit e i.val)) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loadedWords := runDecoded (inspect.take 3) s
  let shifted := execute shiftWord loadedWords
  let inspected := runDecoded inspect s
  let out := execute site.test inspected
  have read : Inspected s inspected (digit e i.val) := inspect_effect s e i counter readable word
  have calcInspect : inspected = execute maskDigit shifted := rfl
  have maskStatus (t : State) : (execute maskDigit t).status = t.status := rfl
  have maskPC (t : State) : (execute maskDigit t).pc = t.pc + 4#64 := rfl
  have inspectedLive : inspected.status = .Running := read.state.trans live
  have shiftedLive : shifted.status = .Running := by
    rwa [calcInspect, maskStatus] at inspectedLive
  have beforeLive : loadedWords.status = .Running := by
    exact (shift_holds loadedWords).1.symm.trans shiftedLive
  have prefixCode : Checked site.offset (inspect.take 3) := by cases site <;> decide +kernel
  obtain ⟨_, preReplay, before⟩ := wrapper_fragment prefixCode pc loaded beforeLive
  have shiftedAt : shifted.pc = base + BitVec.ofNat 64 (site.offset + 16) := by
    have p := read.pc
    rw [calcInspect, maskPC, pc, BitVec.add_assoc, ← BitVec.ofNat_add] at p
    have rhs : base + BitVec.ofNat 64 (site.offset + 20) = (base + BitVec.ofNat 64 (site.offset + 16)) + 4#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [rhs] at p
    bv_omega
  have prefixAt : loadedWords.pc = base + BitVec.ofNat 64 (site.offset + 12) := by
    have h := (shift_holds loadedWords).2
    change shifted.pc = _ at h
    rw [shiftedAt] at h
    have rhs : base + BitVec.ofNat 64 (site.offset + 16) = (base + BitVec.ofNat 64 (site.offset + 12)) + 4#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [rhs] at h
    bv_omega
  have shiftCode : decodeAt wrapperImage (site.offset + 12) = some shiftWord := by cases site <;> decide +kernel
  have shiftFits : site.offset + 12 < 2 ^ 64 := by cases site <;> decide +kernel
  have middle := wrapper_step (.pure (PureOperation.variableShiftRight64 .x10 .x10 .x11)) prefixAt
    shiftFits shiftCode (before.keeps_code loaded) beforeLive shiftedLive
  have lastCode : Checked (site.offset + 16) [maskDigit, site.test] := by cases site <;> decide +kernel
  have exactEnd : runDecoded [maskDigit, site.test] shifted = out := by
    change execute site.test (execute maskDigit shifted) = out
    rw [← calcInspect]
  have outLive : out.status = .Running := (test_holds site inspected).trans inspectedLive
  have lastLive : (runDecoded [maskDigit, site.test] shifted).status = .Running := exactEnd.symm ▸ outLive
  obtain ⟨_, postReplay, last⟩ := wrapper_fragment lastCode shiftedAt
    (shifted_loaded base loadedWords (before.keeps_code loaded)) lastLive
  rw [exactEnd] at last
  have branchEffect : out = match site with
      | .scan => if digit e i.val = 0 then inspected.advancePC else inspected.setPC (inspected.pc + 52#64)
      | .round => if digit e i.val = 0 then inspected.setPC (inspected.pc + 64#64) else inspected.advancePC := by
    cases site
    · exact scan_branch inspected (digit e i.val) read.zero
    · change (if inspected.pstate.z then inspected.setPC (inspected.pc + 64#64) else inspected.advancePC) = _
      by_cases z : digit e i.val = 0 <;> simp [read.zero, z]
  have inspectedPC : inspected.pc = s.pc + 20#64 := read.pc
  have observed := (before.append middle).append last
  rw [preReplay.decoded_events, postReplay.decoded_events] at observed
  change LinkedExecution (imageAt base) s
    ((decodedEvents (inspect.take 3) s ++ [instructionObservation shiftWord loadedWords]) ++
      decodedEvents [maskDigit, site.test] shifted) out at observed
  have joined : inspect ++ [site.test] = ((inspect.take 3) ++ [shiftWord]) ++ [maskDigit, site.test] := rfl
  have trace : decodedEvents (inspect ++ [site.test]) s =
      (decodedEvents (inspect.take 3) s ++ [instructionObservation shiftWord loadedWords]) ++
        decodedEvents [maskDigit, site.test] shifted := by
    rw [joined, decodedEvents_append, decodedEvents_append]
    rfl
  rw [← trace] at observed
  refine ⟨observed, read, ?_, ?_, ?_, ?_⟩
  · change out.pc = _
    rw [branchEffect]
    cases site <;> by_cases z : digit e i.val = 0 <;>
      simp only [DigitSite.next, z, if_true, if_false, State.advancePC, State.setPC, inspectedPC, pc,
        DigitSite.offset, BitVec.add_assoc] <;> rfl
  · change out.mem = s.mem
    rw [branchEffect]
    cases site <;> dsimp only <;> split <;> exact read.memory
  · change out.sp = s.sp
    rw [branchEffect]
    cases site <;> dsimp only <;> split <;> exact read.stack
  · exact (test_holds site inspected).trans read.state

theorem DigitSite.path (site : DigitSite) {base : Word} {s : State} (e : Nat) (i : Fin 96)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (exponentAddress s i.val) 8 = true)
    (word : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16)) :
    let inspected := runDecoded inspect s
    let out := execute site.test inspected
    ∃ events, LinkedExecution (imageAt base) s events out ∧ Inspected s inspected (digit e i.val) ∧
      out.pc = base + BitVec.ofNat 64 (site.next (digit e i.val)) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status :=
  ⟨_, site.path_observed e i pc loaded live counter readable word⟩

end Crypto.BlsFpPow.ARM64.Standard
