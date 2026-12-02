import Proofs.AES128CTR.ARM64SboxLoop
import Proofs.AES128CTR.ARM64LinkedSlice
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def multiplyIterationCode : List Arm64.Instr :=
  timesXCode ++ [coefficientLoad] ++ coefficientCode ++ multiplyControl

theorem sbox_instruction_widths : ∀ a ∈ sboxInstructions, a.size = 4 := by
  have verify : sboxInstructions.all (fun a => decide (a.size = 4)) = true := by decide +kernel
  exact fun a member => of_decide_eq_true (List.all_eq_true.mp verify a member)

theorem sbox_checked_slice {start : Nat} {ops : List Arm64.Instr} (aligned : start % 4 = 0)
    (range : start + 4 * ops.length < 2 ^ 64)
    (checked : checkStraightLine (routineSlice sboxInstructions start ops.length) 0 ops = true) :
    checkStraightLine (routineImage sboxInstructions) start ops = true :=
  checked_routine_slice aligned (routine_slice_code _ _ _ aligned sbox_instruction_widths) range checked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem multiply_iterations_native_bound (site : Fin 4) :
    checkStraightLine (routineImage sboxInstructions) (multiplySites.get site) multiplyIterationCode = true := by
  apply sbox_checked_slice <;> fin_cases site <;> decide +kernel

set_option maxRecDepth 8192 in
theorem multiply_setup_native_bound (site : Fin 4) :
    checkStraightLine (routineImage sboxInstructions) (multiplySites.get site - 40)
      (multiplyPrelude (multiplyDisplacements.get site)) = true := by
  apply sbox_checked_slice <;> fin_cases site <;> decide +kernel

private theorem decoded_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (Arm64.execInstWithSvc Arm64.noSyscalls op s)

theorem multiplication_iteration_decoded (s : Arm64.State) :
    runDecoded multiplyIterationCode s = multiplyIteration s := by
  simp only [multiplyIteration, multiplyIterationCode, decoded_append]

attribute [local irreducible] runDecoded multiplyIteration timesXCode coefficientCode multiplyControl

theorem multiply_iteration_replay (base : BitVec 64) (s : Arm64.State) (site : Fin 4) (i : Fin 8)
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (readable : s.mem.canRead (coefficientAddress s) 8 = true) :
    CtrNativeRun base s (decodedEvents multiplyIterationCode s) (multiplyIteration s) := by
  have done : (runDecoded multiplyIterationCode s).status = .Running := by
    rw [multiplication_iteration_decoded, (multiply_iteration_effect s i counter readable).2.2.2.1]
    exact live
  rw [← multiplication_iteration_decoded]
  exact native_observed_fragment (routine := .sbox) (multiply_iterations_native_bound site) pc loaded done

theorem decreasing_coefficient (i : Fin 8) (positive : i.val ≠ 0) :
    BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1) := by
  have check : ∀ j : Fin 8, j.val ≠ 0 →
      BitVec.ofNat 64 j.val - 1#64 = BitVec.ofNat 64 (j.val - 1) := by decide +kernel
  exact check i positive

def multiplyLoopEvents : Nat → Arm64.State → List InstructionObservation
  | 0, _ => []
  | n + 1, s => decodedEvents multiplyIterationCode s ++ multiplyLoopEvents n (multiplyIteration s)

theorem multiply_loop_replay (base : BitVec 64) (site : Fin 4) (s : Arm64.State) (count : Nat) (bound : count ≤ 8)
    (atLoop : 0 < count → s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site))
    (counter : 0 < count → s.readReg64 .x20 = BitVec.ofNat 64 (count - 1))
    (reads : ∀ i, i < count → s.mem.canRead (coefficientSlot s i) 8 = true)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (multiplyLoopEvents count s) (runMultiplication s count) := by
  induction count generalizing s with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let next := multiplyIteration s
    have index : s.readReg64 .x20 = BitVec.ofNat 64 i.val := counter (by omega)
    have coeff : coefficientAddress s = coefficientSlot s n := by rw [coefficientAddress, coefficientSlot, index]
    have canRead : s.mem.canRead (coefficientAddress s) 8 = true := by rw [coeff]; exact reads n (by omega)
    have replay := multiply_iteration_replay base s site i (atLoop (by omega)) live loaded index canRead
    obtain ⟨_, _, mem, status, _, idx, kept, cursor⟩ := multiply_iteration_effect s i index canRead
    have restPC (more : 0 < n) : next.pc =
        CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site) := by
      have notLast : i ≠ 0 := fun h => (Nat.ne_of_gt more) (congrArg Fin.val h)
      rw [cursor, if_neg notLast]
      exact atLoop (by omega)
    have restCounter (more : 0 < n) : next.readReg64 .x20 = BitVec.ofNat 64 (n - 1) :=
      idx.trans (decreasing_coefficient i (Nat.ne_of_gt more))
    have restReads (j : Nat) (valid : j < n) : next.mem.canRead (coefficientSlot next j) 8 = true := by
      unfold coefficientSlot
      rw [mem, kept]
      exact reads j (by omega)
    exact replay.append (ih next (by omega) restPC restCounter restReads (status.trans live) (replay.keeps_code loaded))

def multiplyStackEvents (site : Fin 4) (s : Arm64.State) : List InstructionObservation :=
  let prep := multiplyPrelude (multiplyDisplacements.get site)
  decodedEvents prep s ++ multiplyLoopEvents 8 (runDecoded prep s)

theorem multiply_stack_replay (base : BitVec 64) (s : Arm64.State) (site : Fin 4)
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site - 40))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    (reads : ∀ i : Fin 8, s.mem.canRead ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
      (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true) :
    CtrNativeRun base s (multiplyStackEvents site s) (multiplyStack site s) := by
  let ready := runDecoded (multiplyPrelude (multiplyDisplacements.get site)) s
  obtain ⟨_, _, count, origin, memory, status, _, endPC⟩ := multiply_prelude_effect s site
  have running : ready.status = .Running := status.trans live
  have endOffset : ∀ i : Fin 4, multiplySites.get i - 40 + 40 = multiplySites.get i := by decide +kernel
  have loopPC : ready.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplySites.get site) := by
    rw [endPC, pc, BitVec.add_assoc, ← BitVec.ofNat_add, endOffset]
  have loopReads (i : Nat) (fit : i < 8) : ready.mem.canRead (coefficientSlot ready i) 8 = true := by
    unfold coefficientSlot
    rw [memory, origin]
    exact reads ⟨i, fit⟩
  have prep := native_observed_fragment (routine := .sbox) (multiply_setup_native_bound site) pc loaded running
  have loop := multiply_loop_replay base site ready 8 (by decide)
    (fun _ => loopPC) (fun _ => count) loopReads running (prep.keeps_code loaded)
  exact prep.append loop

end Crypto.AES128CTR.ARM64
