import Proofs.AES128CTR.ARM64SboxNativeCore
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem multiply_public_checked : checkPublicFragment [20#5, 21#5] multiplyIterationCode = true := by
  decide +kernel

private theorem multiply_prelude_public_checked (site : Fin 4) :
    checkPublicFragment [] (multiplyPrelude (multiplyDisplacements.get site)) = true := by
  fin_cases site <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem multiply_loop_public (base : BitVec 64) (site : Fin 4) (s t : Arm64.State) (n : Nat) (fit : n ≤ 8)
    (same : PublicRegisters [20#5, 21#5] s t)
    (atLoop : 0 < n → s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site))
    (count : 0 < n → s.readReg64 .x20 = BitVec.ofNat 64 (n - 1))
    (readS : ∀ i < n, s.mem.canRead (coefficientSlot s i) 8 = true)
    (readT : ∀ i < n, t.mem.canRead (coefficientSlot t i) 8 = true)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (loadS : CtrCodeLoaded base s.mem) (loadT : CtrCodeLoaded base t.mem) :
    multiplyLoopEvents n s = multiplyLoopEvents n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    have isS : s.readReg64 .x20 = BitVec.ofNat 64 i.val := count (by omega)
    have isT : t.readReg64 .x20 = BitVec.ofNat 64 i.val := (same.values 20#5 (by decide)).symm.trans isS
    have address (u : Arm64.State) (h : u.readReg64 .x20 = BitVec.ofNat 64 i.val) :
        coefficientAddress u = coefficientSlot u n := by
      rw [coefficientAddress, coefficientSlot, h]
    have rS : s.mem.canRead (coefficientAddress s) 8 = true := by rw [address s isS]; exact readS n (by omega)
    have rT : t.mem.canRead (coefficientAddress t) 8 = true := by rw [address t isT]; exact readT n (by omega)
    obtain ⟨_, _, memS, statusS, _, nextCount, coeffS, nextPC⟩ := multiply_iteration_effect s i isS rS
    obtain ⟨_, _, memT, statusT, _, _, coeffT, _⟩ := multiply_iteration_effect t i isT rT
    have onS := atLoop (by omega)
    have onT := same.pc.symm.trans onS
    have nativeS := multiply_iteration_replay base s site i onS liveS loadS isS rS
    have nativeT := multiply_iteration_replay base t site i onT liveT loadT isT rT
    have replayS := replay_observed_fragment (routine := .sbox) (multiply_iterations_native_bound site) onS loadS
      (by rw [multiplication_iteration_decoded, statusS]; exact liveS)
    have replayT := replay_observed_fragment (routine := .sbox) (multiply_iterations_native_bound site) onT loadT
      (by rw [multiplication_iteration_decoded, statusT]; exact liveT)
    obtain ⟨first, progressed⟩ := replay_public replayS replayT same (by intro h; cases h) multiply_public_checked
    rw [multiplication_iteration_decoded, multiplication_iteration_decoded] at progressed
    have label (more : 0 < n) : (multiplyIteration s).pc =
        CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site) := by
      rw [nextPC, if_neg (fun h : i = 0 => (Nat.ne_of_gt more) (congrArg Fin.val h))]
      exact onS
    have counter (more : 0 < n) : (multiplyIteration s).readReg64 .x20 = BitVec.ofNat 64 (n - 1) :=
      nextCount.trans (decreasing_coefficient i (Nat.ne_of_gt more))
    have afterS (j : Nat) (valid : j < n) : (multiplyIteration s).mem.canRead (coefficientSlot (multiplyIteration s) j) 8 = true := by
      unfold coefficientSlot
      rw [memS, coeffS]
      exact readS j (by omega)
    have afterT (j : Nat) (valid : j < n) : (multiplyIteration t).mem.canRead (coefficientSlot (multiplyIteration t) j) 8 = true := by
      unfold coefficientSlot
      rw [memT, coeffT]
      exact readT j (by omega)
    have tail := ih _ _ (by omega) progressed label counter afterS afterT (statusS.trans liveS) (statusT.trans liveT)
      (nativeS.keeps_code loadS) (nativeT.keeps_code loadT)
    exact congrArg₂ List.append first tail

set_option maxRecDepth 8192 in
private theorem multiply_stack_public (base : BitVec 64) (site : Fin 4) (s t : Arm64.State)
    (same : PublicRegisters [] s t)
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site - 40))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (loadS : CtrCodeLoaded base s.mem) (loadT : CtrCodeLoaded base t.mem)
    (readsS : ∀ i : Fin 8, s.mem.canRead ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
      (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true)
    (readsT : ∀ i : Fin 8, t.mem.canRead ((t.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
      (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true) :
    multiplyStackEvents site s = multiplyStackEvents site t := by
  let pre := multiplyPrelude (multiplyDisplacements.get site)
  let opened := runDecoded pre s
  let other := runDecoded pre t
  obtain ⟨_, _, indexS, ptrS, memoryS, statusS, _, cursorS⟩ := multiply_prelude_effect s site
  obtain ⟨_, _, indexT, ptrT, memoryT, statusT, _, _⟩ := multiply_prelude_effect t site
  have prepS := replay_observed_fragment (routine := .sbox) (multiply_setup_native_bound site) pc loadS (statusS.trans liveS)
  have prepT := replay_observed_fragment (routine := .sbox) (multiply_setup_native_bound site) (same.pc.symm.trans pc)
    loadT (statusT.trans liveT)
  have noFlags : needsFlags pre = false := by fin_cases site <;> decide +kernel
  obtain ⟨first, front⟩ := replay_public prepS prepT same (by intro h; rw [noFlags] at h; cases h)
    (multiply_prelude_public_checked site)
  have pair : PublicRegisters [20#5, 21#5] opened other := by
    refine ⟨front.pc, front.stack, ?_⟩
    intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl
    · exact indexS.trans indexT.symm
    · exact ptrS.trans ((congrArg (· + BitVec.ofNat 64 (multiplyDisplacements.get site)) same.stack).trans ptrT.symm)
  have endOffset : ∀ i : Fin 4, multiplySites.get i - 40 + 40 = multiplySites.get i := by decide +kernel
  have loopPC : opened.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site) := by
    rw [cursorS, pc, BitVec.add_assoc, ← BitVec.ofNat_add, endOffset]
  have readS (i : Nat) (fit : i < 8) : opened.mem.canRead (coefficientSlot opened i) 8 = true := by
    unfold coefficientSlot
    rw [memoryS, ptrS]
    exact readsS ⟨i, fit⟩
  have readT (i : Nat) (fit : i < 8) : other.mem.canRead (coefficientSlot other i) 8 = true := by
    unfold coefficientSlot
    rw [memoryT, ptrT]
    exact readsT ⟨i, fit⟩
  have accumulatedS := native_observed_fragment (routine := .sbox) (multiply_setup_native_bound site) pc loadS (statusS.trans liveS)
  have accumulatedT := native_observed_fragment (routine := .sbox) (multiply_setup_native_bound site) (same.pc.symm.trans pc)
    loadT (statusT.trans liveT)
  have tail := multiply_loop_public base site opened other 8 (by decide) pair (fun _ => loopPC) (fun _ => indexS)
    readS readT (statusS.trans liveS) (statusT.trans liveT) (accumulatedS.keeps_code loadS) (accumulatedT.keeps_code loadT)
  exact congrArg₂ List.append first tail

set_option maxRecDepth 8192 in
private theorem sbox_operation_public (base : BitVec 64) (s t : Arm64.State) (op : SboxStep) (off : Nat)
    (checked : sboxStepCheck off op = true) (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 off)
    (same : PublicRegisters [] s t) (stackS : SboxScratch s) (stackT : SboxScratch t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (loadS : CtrCodeLoaded base s.mem) (loadT : CtrCodeLoaded base t.mem) :
    sboxOperationEvents op s = sboxOperationEvents op t := by
  have afterS := (sbox_step_effect op s stackS).2.2.2.1.trans liveS
  have afterT := (sbox_step_effect op t stackT).2.2.2.1.trans liveT
  have localEffects (code : List Arm64.Instr)
      (identity : Crypto.Poly1305.ARM64.checkStraightLine
        (Crypto.Poly1305.ARM64.routineImage sboxInstructions) off code = true)
      (data : checkPublicFragment [] code = true) (flags : needsFlags code = false)
      (statusS : (runDecoded code s).status = .Running) (statusT : (runDecoded code t).status = .Running) :
      decodedEvents code s = decodedEvents code t := by
    have runS := replay_observed_fragment (routine := .sbox) identity pc loadS statusS
    have runT := replay_observed_fragment (routine := .sbox) identity (same.pc.symm.trans pc) loadT statusT
    exact (replay_public runS runT same (by intro h; rw [flags] at h; cases h) data).1
  cases op with
  | multiply site =>
    have offset : off = multiplySites.get site - 40 := of_decide_eq_true checked
    have reads (u : Arm64.State) (a : SboxScratch u) (i : Fin 8) :
        u.mem.canRead ((u.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) + (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true := by
      rw [multiply_slot_address]
      exact a.read (multiplySlot site) i
    exact multiply_stack_public base site s t same (by rwa [offset] at pc) liveS liveT loadS loadT (reads s stackS) (reads t stackT)
  | square =>
    exact localEffects squareCode (sbox_local_checked checked) (by decide +kernel) (by decide) afterS afterT
  | copyResult =>
    exact localEffects copyResultCode (sbox_local_checked checked) (by decide +kernel) (by decide) afterS afterT
  | save slot =>
    exact localEffects (sboxStoreCode slot.castSucc) (sbox_local_checked checked)
      (by fin_cases slot <;> decide +kernel) (by fin_cases slot <;> decide) afterS afterT
  | affine =>
    exact localEffects affineCode (sbox_local_checked checked) (by decide +kernel) (by decide) afterS afterT

set_option maxRecDepth 8192 in
private theorem sbox_steps_public (base : BitVec 64) (s t : Arm64.State) (steps : List SboxStep) (off : Nat)
    (checked : sboxPlanCheck off steps = true) (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 off)
    (same : PublicRegisters [] s t) (stackS : SboxScratch s) (stackT : SboxScratch t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (loadS : CtrCodeLoaded base s.mem) (loadT : CtrCodeLoaded base t.mem) :
    sboxStepsEvents steps s = sboxStepsEvents steps t := by
  induction steps generalizing s t off with
  | nil => rfl
  | cons op next ih =>
    simp only [sboxPlanCheck, Bool.and_eq_true] at checked
    have front := sbox_operation_public base s t op off checked.1 pc same stackS stackT liveS liveT loadS loadT
    have runS := sbox_operation_native base s op off checked.1 pc stackS liveS loadS
    have runT := sbox_operation_native base t op off checked.1 (same.pc.symm.trans pc) stackT liveT loadT
    obtain ⟨_, scratchS, spS, runningS, pcS, _⟩ := sbox_step_effect op s stackS
    obtain ⟨_, scratchT, spT, runningT, pcT, _⟩ := sbox_step_effect op t stackT
    have nextPC : (runSboxStep op s).pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (off + 4 * (sboxStepCode op).length) := by
      rw [pcS, pc, BitVec.add_assoc, BitVec.ofNat_add]
    have after : PublicRegisters [] (runSboxStep op s) (runSboxStep op t) := by
      refine ⟨?_, spS.trans (same.stack.trans spT.symm), by simp⟩
      rw [pcS, pcT, same.pc]
    have tail := ih _ _ _ checked.2 nextPC after scratchS scratchT (runningS.trans liveS) (runningT.trans liveT)
      (runS.keeps_code loadS) (runT.keeps_code loadT)
    exact congrArg₂ List.append front tail

theorem sbox_core_public (base : BitVec 64) (s t : Arm64.State)
    (pc : s.pc = CtrRoutine.sbox.address base + 0x1c#64) (same : PublicRegisters [] s t)
    (stackS : SboxScratch s) (stackT : SboxScratch t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (loadS : CtrCodeLoaded base s.mem) (loadT : CtrCodeLoaded base t.mem) :
    sboxStepsEvents sboxSteps s = sboxStepsEvents sboxSteps t :=
  sbox_steps_public base s t sboxSteps 0x1c sbox_plan_checked pc same stackS stackT liveS liveT loadS loadT

end Crypto.AES128CTR.ARM64
