import Proofs.AES128CTR.X86SboxScratch

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

inductive SboxOperation where
  | square
  | store (slot : Fin 5)
  | multiply (slot : Fin 5)

def sboxOperations : List SboxOperation :=
  [.square, .store 2, .store 0, .multiply 1, .store 3, .store 0,
   .square, .store 0, .square, .store 4, .store 0, .multiply 3,
   .store 0, .square, .store 0, .square, .store 0, .square, .store 0, .square,
   .store 0, .multiply 4, .store 0, .multiply 2]

def sboxOperationCode : SboxOperation → List Instr
  | .square => squareCode
  | .store slot => storeScratchCode (workspaceOffset slot)
  | .multiply slot => multiplyPrep ++ multiplyBody (workspaceOffset slot) ++ multiplyBranch (workspaceOffset slot)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem sbox_operations_bound :
    ((sboxInstructions.drop 29).take (472 - 29)).mapM decodeChunk =
      some (sboxOperations.flatMap sboxOperationCode) := by
  decide +kernel

def sboxSpan : SboxOperation → Nat
  | .square => 104
  | .store slot => (#v[39, 40, 64, 64, 64] : Vector Nat 5).get slot
  | .multiply slot => if workspaceOffset slot < 128 then 166 else 169

def runSboxOperation (s : Cpu) : SboxOperation → Cpu
  | .square => execute squareCode s
  | .store slot => execute (storeScratchCode (workspaceOffset slot)) s
  | .multiply slot => runMultiplication (execute multiplyPrep s) (workspaceOffset slot) 8

structure SboxWorkspace where
  planes : Fin 5 → Planes 64
  result : Planes 64

private theorem workspace_eq {a b : SboxWorkspace}
    (planes : a.planes = b.planes) (result : a.result = b.result) : a = b := by
  cases a
  cases b
  cases planes
  cases result
  rfl

def sboxWorkspace (s : Cpu) : SboxWorkspace :=
  ⟨fun slot => scratchPlanes s (workspaceOffset slot), squareOutputs s⟩

def sboxOperationRef (w : SboxWorkspace) : SboxOperation → SboxWorkspace
  | .square => {w with result := square (w.planes 0)}
  | .store slot => {w with planes := Function.update w.planes slot w.result}
  | .multiply slot => {w with result := multiply (w.planes 0) (w.planes slot)}

structure SboxRegisters (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  output : out.regs.get .rdi = s.regs.get .rdi
  running : out.ms = none

attribute [local irreducible] execute runMultiplication

set_option maxHeartbeats 750000 in
theorem sbox_operation_effect (s : Cpu) (op : SboxOperation) (live : s.ms = none)
    (branchAddress : canonical (s.rip + 29#64) = true) :
    let out := runSboxOperation s op
    sboxWorkspace out = sboxOperationRef (sboxWorkspace s) op ∧ SboxRegisters s out ∧
      out.rip = s.rip + BitVec.ofNat 64 (sboxSpan op) := by
  cases op with
  | square =>
    dsimp only [runSboxOperation]
    obtain ⟨value, _, mem, active, stack, output, pc⟩ := square_effect s live
    refine ⟨?_, ⟨stack, output, active⟩, pc⟩
    apply workspace_eq
    · funext i
      change scratchPlanes (execute squareCode s) (workspaceOffset i) =
        scratchPlanes s (workspaceOffset i)
      unfold scratchPlanes
      rw [mem, stack]
    · exact value.trans (congrArg square (square_inputs_stack s))
  | store slot =>
    dsimp only [runSboxOperation]
    obtain ⟨_, regs, active, _⟩ := store_scratch_effect s (workspaceOffset slot) live
    have stack := congrArg (fun rs : Regs => rs.get .rsp) regs
    have output := congrArg (fun rs : Regs => rs.get .rdi) regs
    refine ⟨?_, ⟨stack, output, active⟩, store_workspace_span s slot live⟩
    apply workspace_eq
    · funext j
      change scratchPlanes (execute (storeScratchCode (workspaceOffset slot)) s) (workspaceOffset j) =
        Function.update (sboxWorkspace s).planes slot (squareOutputs s) j
      by_cases eq : j = slot
      · subst j
        rw [Function.update_self]
        exact stored_scratch_planes s _ live
      · rw [Function.update_of_ne eq]
        exact scratch_planes_stable s slot j eq live
    · change squareOutputs (execute (storeScratchCode (workspaceOffset slot)) s) = squareOutputs s
      unfold squareOutputs
      rw [regs]
  | multiply slot =>
    dsimp only [runSboxOperation]
    let before := execute multiplyPrep s
    obtain ⟨zero, count, memory, beforeStack, beforeOutput, active, cursor⟩ := multiply_prep_effect s live
    change before.mem = _ at memory
    change before.regs.get .rsp = _ at beforeStack
    have address : canonical before.rip = true := by rwa [cursor]
    obtain ⟨value, _, mem, stack, output, running, pc⟩ :=
      multiplication_effect before (workspaceOffset slot) count zero active address
    refine ⟨?_, ⟨stack.trans beforeStack, output.trans beforeOutput, running⟩, ?_⟩
    · apply workspace_eq
      · funext i
        change scratchPlanes (runMultiplication before (workspaceOffset slot) 8) (workspaceOffset i) =
          scratchPlanes s (workspaceOffset i)
        unfold scratchPlanes
        rw [mem, memory, stack, beforeStack]
      · change squareOutputs (runMultiplication before (workspaceOffset slot) 8) = _
        rw [value, square_inputs_stack]
        have coeff : (fun i : Fin 8 => before.readMem .q
          (before.regs.get .rsp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 (workspaceOffset slot))) =
            scratchPlanes s (workspaceOffset slot) := by
          funext i
          simp only [Cpu.readMem, scratchPlanes, laneAddress, memory, beforeStack, BitVec.add_assoc]
          rw [BitVec.add_comm (BitVec.ofNat 64 (8 * i.val))]
        have input : scratchPlanes before 0 = scratchPlanes s 0 := by
          funext i
          unfold scratchPlanes
          rw [memory, beforeStack]
        change multiply (scratchPlanes before 0) (fun i : Fin 8 => before.readMem .q
          (before.regs.get .rsp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 (workspaceOffset slot))) = _
        rw [input, coeff]
        rfl
    · change (runMultiplication before (workspaceOffset slot) 8).rip = _
      rw [pc, cursor, BitVec.add_assoc]
      by_cases short : workspaceOffset slot < 128 <;> simp [sboxSpan, short]

def canonicalSpan (base : Val) (length : Nat) : Prop :=
  ∀ offset ≤ length, canonical (base + BitVec.ofNat 64 offset) = true

theorem sbox_fold_effect (s : Cpu) (ops : List SboxOperation) (live : s.ms = none)
    (addresses : canonicalSpan s.rip ((ops.map sboxSpan).sum + 29)) :
    let out := ops.foldl runSboxOperation s
    sboxWorkspace out = ops.foldl sboxOperationRef (sboxWorkspace s) ∧ SboxRegisters s out ∧
      out.rip = s.rip + BitVec.ofNat 64 ((ops.map sboxSpan).sum) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, ⟨rfl, rfl, live⟩, (BitVec.add_zero _).symm⟩
  | cons op tail ih =>
    let next := runSboxOperation s op
    obtain ⟨workspace, regs, cursor⟩ := sbox_operation_effect s op live (addresses 29 (by omega))
    have span : canonicalSpan next.rip ((tail.map sboxSpan).sum + 29) := by
      intro n valid
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply addresses
      simp only [List.map_cons, List.sum_cons]
      omega
    obtain ⟨out, frame, pc⟩ := ih next regs.running span
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have afterRef := congrArg (fun w => tail.foldl sboxOperationRef w) workspace
    refine ⟨out.trans afterRef, ⟨frame.stack.trans regs.stack, frame.output.trans regs.output, frame.running⟩, ?_⟩
    rw [pc, cursor, BitVec.add_assoc, BitVec.ofNat_add]

private theorem sbox_operation_inverse (w : SboxWorkspace) (same : w.planes 1 = w.planes 0) :
    (sboxOperations.foldl sboxOperationRef w).result = inverse (w.planes 0) := by
  simp only [sboxOperations, List.foldl_cons, List.foldl_nil, sboxOperationRef, Function.update_self,
    Function.update_of_ne (show (1 : Fin 5) ≠ 0 by decide), Function.update_of_ne (show (1 : Fin 5) ≠ 2 by decide),
    Function.update_of_ne (show (2 : Fin 5) ≠ 0 by decide), Function.update_of_ne (show (2 : Fin 5) ≠ 3 by decide),
    Function.update_of_ne (show (2 : Fin 5) ≠ 4 by decide), Function.update_of_ne (show (3 : Fin 5) ≠ 0 by decide),
    Function.update_of_ne (show (3 : Fin 5) ≠ 4 by decide), Function.update_of_ne (show (4 : Fin 5) ≠ 0 by decide),
    same, inverse]

def executeSboxCore (s : Cpu) : Cpu := sboxOperations.foldl runSboxOperation s

theorem sbox_core_effect (s : Cpu) (live : s.ms = none)
    (initial : scratchPlanes s 64 = scratchPlanes s 0)
    (addresses : canonicalSpan s.rip ((sboxOperations.map sboxSpan).sum + 29)) :
    let out := executeSboxCore s
    squareOutputs out = inverse (scratchPlanes s 0) ∧ SboxRegisters s out ∧ out.rip = s.rip + 1983#64 := by
  obtain ⟨data, frame, cursor⟩ := sbox_fold_effect s sboxOperations live addresses
  refine ⟨?_, frame, ?_⟩
  · have result := congrArg SboxWorkspace.result data
    have agree : (sboxWorkspace s).planes 1 = (sboxWorkspace s).planes 0 := initial
    exact result.trans (sbox_operation_inverse _ agree)
  · exact cursor

end Crypto.AES128CTR.X86_64
