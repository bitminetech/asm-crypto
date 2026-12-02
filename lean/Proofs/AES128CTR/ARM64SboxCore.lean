import Proofs.AES128CTR.ARM64SboxIO
import Proofs.AES128CTR.ARM64SboxMemory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Keccak256.ARM64 (decodeChunk)

inductive SboxStep where
  | square
  | copyResult
  | save (slot : Fin 4)
  | multiply (site : Fin 4)
  | affine

def sboxSteps : List SboxStep :=
  [.save 0, .square, .save 1, .copyResult, .multiply 0, .save 2,
   .copyResult, .square, .copyResult, .square, .save 3, .copyResult, .multiply 1,
   .copyResult, .square, .copyResult, .square, .copyResult, .square, .copyResult, .square,
   .copyResult, .multiply 2, .copyResult, .multiply 3, .affine]

def sboxStepCode : SboxStep → List Arm64.Instr
  | .square => squareCode
  | .copyResult => copyResultCode
  | .save slot => sboxStoreCode slot.castSucc
  | .multiply site => multiplyPrelude (multiplyDisplacements.get site) ++ timesXCode ++
      [coefficientLoad] ++ coefficientCode ++ multiplyControl
  | .affine => affineCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem sbox_core_bound :
    ((sboxInstructions.drop 7).take ((0x5f8 - 0x1c) / 4)).mapM decodeChunk =
      some (sboxSteps.flatMap sboxStepCode) := by
  decide +kernel

def runSboxStep (step : SboxStep) (s : Arm64.State) : Arm64.State :=
  match step with
  | .multiply site => multiplyStack site s
  | _ => runDecoded (sboxStepCode step) s

structure SboxPlanes where
  inputs : Planes 64
  results : Planes 64
  saved : Fin 4 → Planes 64

def sboxPlanes (s : Arm64.State) : SboxPlanes :=
  ⟨squareInputs s, squareOutputs s, readSboxSlot s.mem s.sp⟩

def sboxStepPlanes (p : SboxPlanes) : SboxStep → SboxPlanes
  | .square => { p with results := square p.inputs }
  | .copyResult => { p with inputs := p.results }
  | .save slot =>
      let planes := if slot = 0 then p.inputs else p.results
      { p with saved := Function.update p.saved slot planes }
  | .multiply site => { p with results := multiply p.inputs (p.saved (multiplySlot site)) }
  | .affine => { p with inputs := affine p.results }

structure SboxScratch (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  read : ∀ (slot : Fin 4) (i : Fin 8),
    s.mem.canRead (sboxSlot s.sp slot + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ (slot : Fin 4) (i : Fin 8),
    s.mem.canWrite (sboxSlot s.sp slot + BitVec.ofNat 64 (8 * i.val)) 8 = true

def outsideSboxScratch (sp p : BitVec 64) : Prop :=
  ∀ slot : Fin 4, 64 ≤ (p - sboxSlot sp slot).toNat

structure SboxCoreFrame (s out : Arm64.State) : Prop where
  pointers : SboxPointers s out
  readable : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true
  writable : ∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true
  cells : ∀ p, outsideSboxScratch s.sp p → out.mem.cells p = s.mem.cells p

private theorem unchanged_frame {s out : Arm64.State} (pointers : SboxPointers s out)
    (sameMem : out.mem = s.mem) : SboxCoreFrame s out := by
  refine ⟨pointers, ?_, ?_, fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) sameMem⟩
  · intro p n h
    rwa [sameMem]
  · intro p n h
    rwa [sameMem]

theorem SboxCoreFrame.trans {a b c : Arm64.State} (ab : SboxCoreFrame a b) (bc : SboxCoreFrame b c)
    (stack : b.sp = a.sp) : SboxCoreFrame a c := by
  refine ⟨ab.pointers.trans bc.pointers, fun p n h => bc.readable p n (ab.readable p n h),
    fun p n h => bc.writable p n (ab.writable p n h), ?_⟩
  intro p outside
  have fresh : outsideSboxScratch b.sp p := by rwa [stack]
  exact (bc.cells p fresh).trans (ab.cells p outside)

private theorem saved_slot_address (s : Arm64.State) (slot : Fin 4) :
    sboxStoreAddress slot.castSucc s = sboxSlot s.sp slot := by
  fin_cases slot <;> rfl

private theorem saved_slot_value (s : Arm64.State) (slot : Fin 4) :
    sboxStoreValue slot.castSucc s = (if slot = 0 then squareInputs s else squareOutputs s) := by
  fin_cases slot <;> rfl

private theorem scratch_preserved (s out : Arm64.State) (access : SboxScratch s)
    (sp : out.sp = s.sp) (mem : out.mem = s.mem) : SboxScratch out := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Arm64.State.spAligned, sp] using access.aligned
  · intro slot i
    rw [sp, mem]
    exact access.read slot i
  · intro slot i
    rw [sp, mem]
    exact access.write slot i

set_option maxRecDepth 4096 in
theorem sbox_step_effect (step : SboxStep) (s : Arm64.State) (scratch : SboxScratch s) :
    let out := runSboxStep step s
    sboxPlanes out = sboxStepPlanes (sboxPlanes s) step ∧ SboxScratch out ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + BitVec.ofNat 64 (4 * (sboxStepCode step).length) ∧
      SboxCoreFrame s out := by
  obtain ⟨keptInputs, keptResults, keptAffine⟩ := sbox_arithmetic_preserves_buffers s
  obtain ⟨squarePtr, copyPtr, affinePtr, _, _⟩ := sbox_arithmetic_preserves_pointers s
  cases step with
  | square =>
    obtain ⟨value, mem, status, sp, pc⟩ := square_effect s
    refine ⟨?_, scratch_preserved _ _ scratch sp mem, sp, status, pc, unchanged_frame squarePtr mem⟩
    unfold runSboxStep sboxStepPlanes sboxPlanes sboxStepCode
    rw [value, keptInputs, mem, sp]
  | copyResult =>
    obtain ⟨value, mem, status, sp, pc⟩ := copy_result_effect s
    refine ⟨?_, scratch_preserved _ _ scratch sp mem, sp, status, pc, unchanged_frame copyPtr mem⟩
    unfold runSboxStep sboxStepPlanes sboxPlanes sboxStepCode
    rw [value, keptResults, mem, sp]
  | affine =>
    obtain ⟨value, mem, status, sp, pc⟩ := affine_effect s
    refine ⟨?_, scratch_preserved _ _ scratch sp mem, sp, status, pc, unchanged_frame affinePtr mem⟩
    unfold runSboxStep sboxStepPlanes sboxPlanes sboxStepCode
    rw [value, keptAffine, mem, sp]
  | multiply site =>
    have reads (i : Fin 8) : s.mem.canRead ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
        (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true := by
      rw [multiply_slot_address]
      exact scratch.read (multiplySlot site) i
    obtain ⟨value, inputs, mem, status, sp, pc, pointers⟩ := multiply_stack_effect site s reads
    have result : squareOutputs (multiplyStack site s) =
        multiply (squareInputs s) (readSboxSlot s.mem s.sp (multiplySlot site)) := by
      rw [value]
      congr 1
      funext i
      rw [readSboxSlot, readPlanes, multiply_slot_address]
    refine ⟨?_, scratch_preserved _ _ scratch sp mem, sp, status, ?_, unchanged_frame pointers mem⟩
    · unfold runSboxStep sboxPlanes sboxStepPlanes
      rw [result, inputs, mem, sp]
    · fin_cases site <;> exact pc
  | save slot =>
    have writes (i : Fin 8) : s.mem.canWrite (sboxStoreAddress slot.castSucc s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [saved_slot_address]
      exact scratch.write slot i
    let out := runDecoded (sboxStoreCode slot.castSucc) s
    obtain ⟨store, inputs, results, buffer, status, sp, pc, lr⟩ :=
      sbox_store_effect slot.castSucc s scratch.aligned writes
    let planes := if slot = 0 then squareInputs s else squareOutputs s
    have mem : out.mem = writeSboxSlot s.mem s.sp slot planes := by
      rw [store, saved_slot_address, saved_slot_value]
      rfl
    have snapshot : readSboxSlot out.mem s.sp = Function.update (readSboxSlot s.mem s.sp) slot planes := by
      funext j
      by_cases same : j = slot
      · subst j
        rw [mem, Function.update_self, read_sbox_slot_written]
      · rw [mem, Function.update_of_ne same, read_sbox_slot_other _ _ _ _ (Ne.symm same)]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, sp, status, pc, ⟨⟨buffer, lr⟩, ?_, ?_, ?_⟩⟩
    · unfold runSboxStep sboxStepPlanes sboxPlanes sboxStepCode
      change SboxPlanes.mk (squareInputs out) (squareOutputs out) (readSboxSlot out.mem out.sp) = _
      rw [inputs, results, sp, snapshot]
    · change out.spAligned = true
      change out.sp = s.sp at sp
      rw [Arm64.State.spAligned, sp]
      exact scratch.aligned
    · intro j i
      change out.mem.canRead (sboxSlot out.sp j + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [sp, mem]
      exact writeWords_canRead _ _ _ _ _ _ (scratch.read j i)
    · intro j i
      change out.mem.canWrite (sboxSlot out.sp j + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [sp, mem, writeSboxSlot, writeWords_canWrite]
      exact scratch.write j i
    · intro p n granted
      change out.mem.canRead p n = true
      rw [mem]
      exact writeWords_canRead _ _ _ _ _ _ granted
    · intro p n granted
      change out.mem.canWrite p n = true
      rwa [mem, writeSboxSlot, writeWords_canWrite]
    · intro p outside
      change out.mem.cells p = _
      rw [mem]
      exact writeWords_outside _ _ _ _ _ (outside slot)

def executeSboxCore (s : Arm64.State) : Arm64.State := sboxSteps.foldl (fun state step => runSboxStep step state) s

private theorem sbox_fold_effect (steps : List SboxStep) (s : Arm64.State) (scratch : SboxScratch s) :
    let out := steps.foldl (fun state step => runSboxStep step state) s
    sboxPlanes out = steps.foldl sboxStepPlanes (sboxPlanes s) ∧ SboxScratch out ∧
      out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + BitVec.ofNat 64 (4 * (steps.flatMap sboxStepCode).length) ∧ SboxCoreFrame s out := by
  induction steps generalizing s with
  | nil => exact ⟨rfl, scratch, rfl, rfl, by simp, unchanged_frame ⟨rfl, rfl⟩ rfl⟩
  | cons step steps ih =>
    obtain ⟨value, valid, sp, status, pc, frame⟩ := sbox_step_effect step s scratch
    obtain ⟨later, validAfter, spAfter, statusAfter, pcAfter, frameAfter⟩ := ih (runSboxStep step s) valid
    simp only [List.foldl_cons, List.flatMap_cons, List.length_append, Nat.mul_add, BitVec.ofNat_add]
    refine ⟨?_, validAfter, spAfter.trans sp, statusAfter.trans status, ?_, frame.trans frameAfter sp⟩
    · rw [later, value]
    · rw [pcAfter, pc, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem sbox_planes_ref (p : SboxPlanes) :
    (sboxSteps.foldl sboxStepPlanes p).inputs = substitute p.inputs := by
  simp (config := {decide := true}) [sboxSteps, sboxStepPlanes, substitute, inverse, multiplySlot, Vector.get]

attribute [local irreducible] runSboxStep

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sbox_core_effect (s : Arm64.State) (scratch : SboxScratch s) :
    let out := executeSboxCore s
    squareInputs out = substitute (squareInputs s) ∧ SboxScratch out ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 0x5dc#64 ∧ SboxCoreFrame s out := by
  obtain ⟨values, rest⟩ := sbox_fold_effect sboxSteps s scratch
  have length : BitVec.ofNat 64 (4 * (sboxSteps.flatMap sboxStepCode).length) = 0x5dc#64 := by
    decide +kernel
  rw [length] at rest
  refine ⟨?_, rest⟩
  change (sboxPlanes (executeSboxCore s)).inputs = _
  unfold executeSboxCore
  rw [values]
  exact sbox_planes_ref _

end Crypto.AES128CTR.ARM64
