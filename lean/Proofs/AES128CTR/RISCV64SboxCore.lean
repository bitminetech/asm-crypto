import Proofs.AES128CTR.RISCV64SboxScratch

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)

inductive SboxOperation
  | square
  | save (slot : Fin 4)
  | copyResult
  | multiply (slot : Fin 4)

def sboxOperations : List SboxOperation :=
  [.save 0, .square, .save 1, .copyResult, .multiply 0, .save 2,
   .copyResult, .square, .copyResult, .square, .save 3, .copyResult, .multiply 2,
   .copyResult, .square, .copyResult, .square, .copyResult, .square, .copyResult, .square,
   .copyResult, .multiply 3, .copyResult, .multiply 1]

def sboxOperationCode : SboxOperation → List Op
  | .square => squareCode
  | .save slot => saveSboxCode (slot != 0) slot
  | .copyResult => copySboxResultCode
  | .multiply slot => multiplyPrep slot ++ multiplyBody ++ [multiplyBranch]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sbox_operations_bound :
    ((sboxInstructions.drop 17).take (376 - 17)).mapM decodeChunk =
      some (sboxOperations.flatMap sboxOperationCode) := by
  decide +kernel

def sboxSpan : SboxOperation → Nat
  | .square => 52
  | .save _ => 16
  | .copyResult => 16
  | .multiply _ => 122

def runSboxOperation (s : CPU) : SboxOperation → CPU
  | .square => runSquare s
  | .save slot => runDecoded (saveSboxCode (slot != 0) slot) s
  | .copyResult => runDecoded copySboxResultCode s
  | .multiply slot => runMultiplication (runDecoded (multiplyPrep slot) s) 8

structure SboxWorkspace where
  input : Planes 64
  result : Planes 64
  saved : Fin 4 → Planes 64

def sboxWorkspace (s : CPU) : SboxWorkspace :=
  ⟨squareInputs s, squareOutputs s, sboxSlotPlanes s⟩

def sboxOperationRef (w : SboxWorkspace) : SboxOperation → SboxWorkspace
  | .square => {w with result := square w.input}
  | .save slot => {w with saved := Function.update w.saved slot (if slot != 0 then w.result else w.input)}
  | .copyResult => {w with input := w.result}
  | .multiply slot => {w with result := multiply w.input (w.saved slot)}

structure SboxRegisters (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 10#5 = s.reg 10#5

private theorem slots_unchanged (s t : CPU) (mem : t.mem = s.mem) (stack : t.reg 2#5 = s.reg 2#5) :
    sboxSlotPlanes t = sboxSlotPlanes s := by
  unfold sboxSlotPlanes sboxSlotBase
  rw [mem, stack]

attribute [local irreducible] runSquare runDecoded runMultiplication

theorem sbox_operation_effect (s : CPU) (op : SboxOperation) :
    let out := runSboxOperation s op
    sboxWorkspace out = sboxOperationRef (sboxWorkspace s) op ∧ SboxRegisters s out ∧
      out.pc = s.pc + BitVec.ofNat 64 (sboxSpan op) := by
  cases op with
  | square =>
    obtain ⟨value, inputs, mem, stack, pointer, pc⟩ := square_effect s
    refine ⟨?_, ⟨stack, pointer⟩, pc⟩
    simp only [runSboxOperation, sboxWorkspace, sboxOperationRef, value, inputs, slots_unchanged _ _ mem stack]
  | save slot =>
    let out := runDecoded (saveSboxCode (slot != 0) slot) s
    obtain ⟨_, regs, pc⟩ := save_sbox_effect s (slot != 0) slot
    have frame (r : Crypto.RISCV64.Reg) : out.reg r = s.reg r := by
      unfold Crypto.RISCV64.CPU.reg
      rw [regs]
    have inputs : squareInputs out = squareInputs s := funext fun i => frame (inputReg i)
    have outputs : squareOutputs out = squareOutputs s := funext fun i => frame (resultReg i)
    have saved := save_sbox_slots s slot (slot != 0)
    change sboxSlotPlanes out = _ at saved
    refine ⟨?_, ⟨frame 2, frame 10⟩, pc⟩
    change SboxWorkspace.mk (squareInputs out) (squareOutputs out) (sboxSlotPlanes out) = _
    rw [inputs, outputs, saved]
    rfl
  | copyResult =>
    obtain ⟨inputs, outputs, mem, stack, pointer, pc⟩ := copy_sbox_result_effect s
    refine ⟨?_, ⟨stack, pointer⟩, pc⟩
    simp only [runSboxOperation, sboxWorkspace, sboxOperationRef, inputs, outputs, slots_unchanged _ _ mem stack]
  | multiply slot =>
    let ready := runDecoded (multiplyPrep slot) s
    let out := runMultiplication ready 8
    obtain ⟨input, empty, count, coeff, memory, stack, ptr, cursor⟩ := multiply_prep_effect s slot
    obtain ⟨data, kept, unchanged, _, sp, output, pc⟩ := multiplication_effect ready count empty
    have outValue : squareOutputs out = multiply (squareInputs s) (sboxSlotPlanes s slot) := by
      rw [data, input]
      change multiply (squareInputs s) (fun i => ready.mem.read64
        (ready.reg 14#5 + BitVec.ofNat 64 (8 * i.val))) = _
      change ready.reg 14#5 = _ at coeff
      change ready.mem = _ at memory
      rw [coeff, memory]
      rfl
    have outInput := kept.trans input
    have outStack := sp.trans stack
    have outMem := unchanged.trans memory
    refine ⟨?_, ⟨outStack, output.trans ptr⟩, ?_⟩
    · change SboxWorkspace.mk (squareInputs out) (squareOutputs out) (sboxSlotPlanes out) = _
      rw [outValue, outInput, slots_unchanged _ _ outMem outStack]
      rfl
    · change out.pc = _
      rw [pc, cursor, BitVec.add_assoc]
      rfl

private theorem sbox_fold_effect (s : CPU) (ops : List SboxOperation) :
    let out := ops.foldl runSboxOperation s
    sboxWorkspace out = ops.foldl sboxOperationRef (sboxWorkspace s) ∧ SboxRegisters s out ∧
      out.pc = s.pc + BitVec.ofNat 64 ((ops.map sboxSpan).sum) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, ⟨rfl, rfl⟩, (BitVec.add_zero _).symm⟩
  | cons op tail ih =>
    let next := runSboxOperation s op
    obtain ⟨workspace, frame, cursor⟩ := sbox_operation_effect s op
    obtain ⟨data, after, pc⟩ := ih next
    have result := congrArg (fun w => tail.foldl sboxOperationRef w) workspace
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨data.trans result, ⟨after.stack.trans frame.stack, after.output.trans frame.output⟩, ?_⟩
    rw [pc, cursor, BitVec.add_assoc, BitVec.ofNat_add]

private theorem sbox_operation_inverse (w : SboxWorkspace) :
    (sboxOperations.foldl sboxOperationRef w).result = inverse w.input := by
  simp (config := {decide := true}) only [sboxOperations, List.foldl_cons, List.foldl_nil, sboxOperationRef,
    Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 4) ≠ 2 by decide), Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide),
    Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide), if_true, if_false, inverse]

def executeSboxCore (s : CPU) : CPU := sboxOperations.foldl runSboxOperation s

theorem sbox_core_effect (s : CPU) :
    let out := executeSboxCore s
    squareOutputs out = inverse (squareInputs s) ∧ SboxRegisters s out ∧ out.pc = s.pc + 1076#64 := by
  obtain ⟨data, frame, cursor⟩ := sbox_fold_effect s sboxOperations
  exact ⟨(congrArg SboxWorkspace.result data).trans (sbox_operation_inverse _), frame, cursor⟩

end Crypto.AES128CTR.RISCV64
