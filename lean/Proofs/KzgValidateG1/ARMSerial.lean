import Proofs.KzgValidateG1.ARMInfinity
import Proofs.KzgValidateG1.ARMFinish
import Proofs.KzgValidateG1.ARMPlatform

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes setupEvents)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem frameReturnEvents savedRegister)
open Crypto.BlsG1Neg (Point)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)

structure SerialResult (s u : State) : Prop where
  status : u.readReg64 .x0 = status (inputBytes s)
  point : ∀ point, reference (inputBytes s) = some point →
    BlsG1Double.readPoint u.mem (output s).base = point
  frame : ∀ p, ¬(stack s).Contains p → (reference (inputBytes s) = none ∨ ¬(output s).Contains p) →
    u.mem.cells p = s.mem.cells p
  returned : u.pc = s.readReg64 .lr
  sp : u.sp = s.sp
  live : u.status = .Running
  saved : ∀ i : Fin 12, u.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def delegatedTrace (base sp source : Address) : List InstructionObservation :=
  frontTrace base sp source false ++ setupEvents (sp - 96#64) (base + 236#64) 2 ++
    [⟨base + 244#64, pointBase base, sp - 96#64, sp - 96#64, []⟩]

def returnTrace (base sp lr : Address) (infinity : Bool) : List InstructionObservation :=
  frameReturnEvents (base + BitVec.ofNat 64 (finishOffset infinity)) (sp - 96#64) 96#64 lr

def instructionBound : Nat := BlsKeyValidatePoint.ARM64.instructionBound + 39

theorem infinity_serial {base : Address} {s t : State} (r : Resources base s) (f : Front base s t)
    (yes : f.infinity = true) :
    ∃ u, LinkedExecution (imageAt base) s
      ((frontTrace base s.sp (input s).base true ++ infinityTrace base (s.sp - 96#64) (output s).base)
        ++ returnTrace base s.sp (s.readReg64 .lr) true) u ∧ SerialResult s u := by
  obtain ⟨a, write, point⟩ := write_infinity r f yes
  have capture := f.run
  rw [yes] at capture
  have path := capture.append write
  have stable (p : Address) (savedByte : (saved s).Contains p) :
      a.mem.cells p = (frameMem s 96#64).cells p := by
    apply point.outside
    intro dst
    have inside := regionSlice_inside _ _ _ (stack_valid r.stackSpace) (by decide : 2640 + 96 ≤ 2736) p savedByte
    exact r.outputSeparate p dst (.inr inside)
  obtain ⟨u, exit, ret⟩ := restore r path true point.pc point.sp point.live stable
  have spec : reference (inputBytes s) = some infinityPoint := by
    rw [reference_infinity (isInfinity_iff.mp (f.isInfinity.mp yes)), infinity_encoding]
  refine ⟨u, path.append exit, ⟨?_, ?_, ?_, ret.pc, ret.stack, ret.status, ret.saved⟩⟩
  · rw [ret.value, point.status, status, spec]
    rfl
  · intro v found
    rw [spec] at found
    rw [ret.memory, point.point, Option.some.inj found]
  · intro p outside outcome
    have notOut : ¬(output s).Contains p := by simpa [spec] using outcome
    have notSaved : ¬(saved s).Contains p := fun hit =>
      outside (regionSlice_inside _ _ _ (stack_valid r.stackSpace) (by decide : 2640 + 96 ≤ 2736) p hit)
    rw [ret.memory, point.outside p notOut, ← f.memory]
    exact f.frame p notSaved

theorem delegated_serial {base : Address} {s c a : State} {es : List InstructionObservation}
    (r : Resources base s) (entry : Launched base s c)
    (front : LinkedExecution (imageAt base) s (delegatedTrace base s.sp (input s).base) c)
    (other : ¬KzgValidateG1.isInfinity (inputBytes s))
    (run : LinkedExecution (BlsKeyValidatePoint.ARM64.imageAt (pointBase base)) c es a)
    (result : BlsKeyValidatePoint.ARM64.SerialResult c a) :
    ∃ u, LinkedExecution (imageAt base) s
      ((delegatedTrace base s.sp (input s).base ++ es) ++ returnTrace base s.sp (s.readReg64 .lr) false) u
      ∧ SerialResult s u := by
  have valid := stack_valid r.stackSpace
  have childStack := entered_stack entry.stack
  have childOut : BlsKeyValidatePoint.ARM64.outputPoint c = output s := by
    simp [BlsKeyValidatePoint.ARM64.outputPoint, output, entry.point]
  have path := front.append (embed_point run)
  have stable (p : Address) (savedByte : (saved s).Contains p) :
      a.mem.cells p = (frameMem s 96#64).cells p := by
    have inside := regionSlice_inside _ _ _ valid (by decide : 2640 + 96 ≤ 2736) p savedByte
    have notOut : ¬(BlsKeyValidatePoint.ARM64.outputPoint c).Contains p := by
      rw [childOut]
      exact fun h => r.outputSeparate p h (.inr inside)
    have notChild : ¬(BlsKeyValidatePoint.ARM64.stack c).Contains p := by
      rw [childStack]
      exact fun h => regionSlices_disjoint _ _ _ _ _ valid (by decide : 0 + 2640 ≤ 2640)
        (by decide : 2640 + 96 ≤ 2736) p ⟨h, savedByte⟩
    rw [result.frame p notChild (.inr notOut), entry.memory]
  obtain ⟨u, finish, ret⟩ := restore r path false (result.pc.trans entry.link)
    (result.stackRestored.trans entry.stack) result.live stable
  have spec : reference (inputBytes s) = BlsKeyValidatePoint.reference (inputBytes c) := by
    rw [stage_input r entry]
    exact reference_other (fun h => other (isInfinity_iff.mpr h))
  refine ⟨u,path.append finish,⟨?_, ?_, ?_,ret.pc,ret.stack,ret.status,ret.saved⟩⟩
  · rw [ret.value, result.status, status, BlsKeyValidatePoint.status, spec]
  · intro v found
    rw [ret.memory, ← childOut]
    exact result.output v (spec ▸ found)
  · intro p outside outcome
    have notChild : ¬(BlsKeyValidatePoint.ARM64.stack c).Contains p := fun held =>
      outside (regionSlice_inside _ _ _ valid (by decide : 0 + 2640 ≤ 2736) p (childStack ▸ held))
    have notSaved : ¬(saved s).Contains p := fun held =>
      outside (regionSlice_inside _ _ _ valid (by decide : 2640 + 96 ≤ 2736) p held)
    have reject : BlsKeyValidatePoint.reference (inputBytes c) = none ∨
        ¬(BlsKeyValidatePoint.ARM64.outputPoint c).Contains p := by rw [childOut, ← spec]; exact outcome
    rw [ret.memory, result.frame p notChild reject]
    exact entry.frame p notSaved

theorem paired_serial {base : Address} {s t : State}
    (left : Resources base s) (right : Resources base t) (same : BlsKeyValidatePoint.ARM64.SamePublic s t) :
    ∃ u v events, LinkedExecution (imageAt base) s events u ∧
      LinkedExecution (imageAt base) t events v ∧ events.length ≤ instructionBound ∧
      SerialResult s u ∧ SerialResult t v := by
  obtain ⟨a, ⟨af⟩⟩ := front left
  obtain ⟨b, ⟨bf⟩⟩ := front right
  have choice : af.infinity = true ↔ bf.infinity = true := by
    rw [af.isInfinity, bf.isInfinity, same.bytes]
  cases yes : af.infinity with
  | true =>
    have also := choice.mp yes
    obtain ⟨u, ru, doneA⟩ := infinity_serial left af yes
    obtain ⟨v, rv, doneB⟩ := infinity_serial right bf also
    simp only [input, output, ← same.stack, ← same.input, ← same.output, ← same.link] at rv
    refine ⟨u,v,_,ru,rv,?_,doneA,doneB⟩
    simp only [List.length_append]
    have frontCount : (frontTrace base s.sp (input s).base true).length = 29 := rfl
    have storesCount : (infinityTrace base (s.sp - 96#64) (output s).base).length = 23 := rfl
    have returnCount : (returnTrace base s.sp (s.readReg64 .lr) true).length = 7 := rfl
    rw [frontCount, storesCount, returnCount]
    unfold instructionBound BlsKeyValidatePoint.ARM64.instructionBound
    omega
  | false =>
    have also : bf.infinity = false := by
      cases no : bf.infinity
      · rfl
      · have impossible := choice.mpr no
        simp [yes] at impossible
    have noA : ¬KzgValidateG1.isInfinity (inputBytes s) := fun h => by
      have impossible := af.isInfinity.mpr h
      simp [yes] at impossible
    have noB : ¬KzgValidateG1.isInfinity (inputBytes t) := by
      rw [← same.bytes]
      exact noA
    obtain ⟨c, ce, rc⟩ := call_point left af yes
    obtain ⟨d, de, rd⟩ := call_point right bf also
    have child : BlsKeyValidatePoint.ARM64.SamePublic c d := by
      refine ⟨?_, ?_, ?_, ce.link.trans de.link.symm, ?_⟩
      · rw [ce.stack, de.stack, same.stack]
      · rw [ce.input, de.input, same.input]
      · rw [ce.point, de.point, same.output]
      · rw [stage_input left ce, stage_input right de, same.bytes]
    obtain ⟨x, y, es, cx, dy, cost, resX, resY⟩ :=
      BlsKeyValidatePoint.ARM64.paired_serial (admit left ce) (admit right de) child
    obtain ⟨u, ru, doneA⟩ := delegated_serial left ce rc noA cx resX
    obtain ⟨v, rv, doneB⟩ := delegated_serial right de rd noB dy resY
    simp only [input, ← same.stack, ← same.input, ← same.link] at rv
    refine ⟨u,v,_,ru,rv,?_,doneA,doneB⟩
    simp only [List.length_append]
    have frontCount : (delegatedTrace base s.sp (input s).base).length = 32 := rfl
    have returnCount : (returnTrace base s.sp (s.readReg64 .lr) false).length = 7 := rfl
    rw [frontCount, returnCount]
    unfold instructionBound
    omega

end Crypto.KzgValidateG1.ARM64
