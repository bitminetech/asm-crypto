import Proofs.BlsPsi.ARMCopyTrace
import Proofs.BlsPsi.ARMGeometry
import Proofs.BlsFp2Inverse.ARMLinked

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)

structure RealCopyAccess (y : Bool) (s : State) : Prop where
  output : (copiedRegion (s.sp+192#64) 6).Valid
  input : (copiedRegion (s.sp+coordinateOffset y) 6).Valid
  separate : (copiedRegion (s.sp+192#64) 6).Disjoint (copiedRegion (s.sp+coordinateOffset y) 6)
  read : ∀ i : Fin 6, s.mem.canRead (s.sp+coordinateOffset y+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true
  write : ∀ i : Fin 6, s.mem.canWrite (s.sp+192#64+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true

theorem real_copy_access {base : Address} (c : Invocation base) {s : State} {past}
    (path : LinkedExecution (imageAt base) c.cpu past s) (stack : s.sp = c.cpu.sp-384#64) (y : Bool) :
    RealCopyAccess y s := by
  have input : copiedRegion (s.sp+coordinateOffset y) 6 = coefficientArea c.cpu y false := by
    rw [stack,operand_shape]
  have output : copiedRegion (s.sp+192#64) 6 = temporaryReal c.cpu := by
    rw [stack,destination_shape]
  refine ⟨output.symm ▸ real_valid c,input.symm ▸ coefficient_valid c y false,?_,?_,?_⟩
  · rw [output,input]
    exact fun p pair => real_disjoint c y false p pair.symm
  · intro i
    exact caller_region_read _ _ (input.symm ▸ coefficient_valid c y false) (fun p h =>
      keeps_read path p 1 (c.readStack p (scratch_inside c (coefficient_inside c y false (input ▸ h))))) _ _
        (by change Nat.mul 8 (Fin.val i)+8 ≤ 48; fin_cases i <;> decide +kernel)
  · intro i
    exact caller_region_write _ _ (output.symm ▸ real_valid c) (fun p h =>
      keeps_write path p 1 (c.writeStack p (scratch_inside c (real_inside c (output ▸ h))))) _ _
        (by change Nat.mul 8 (Fin.val i)+8 ≤ 48; fin_cases i <;> decide +kernel)

def realSite (y : Bool) : Nat := if y then 204 else 144

def realEvents (y : Bool) (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩] ++
    copyEvents (pc+8#64) sp (sp+coordinateOffset y) (sp+192#64) 3

private theorem real_setup_events (y : Bool) (s : State) :
    decodedEvents (coordinateCopyArgs y) s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩] := by
  simp [coordinateCopyArgs, decodedEvents, instructionObservation, dataAccesses,
   addImm,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
   State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem real_effect {y : Bool} {s : State} (a : RealCopyAccess y s) :
    CoordinateCopy y s (realCopied y s) :=
  real_copied y s a.output a.input a.separate a.read a.write

theorem real_events {y : Bool} {s : State} (a : RealCopyAccess y s) :
    decodedEvents (copyReal y) s = realEvents y s.pc s.sp := by
  have code : copyReal y = coordinateCopyArgs y ++ (List.replicate 3 copyPair).flatten := by cases y <;> rfl
  rw [code,decodedEvents_append,real_setup_events]
  have ready := real_copy_ready y s
  let first := realCopyReady y s
  have d : (copiedRegion (pairTarget first) 6).Valid := by rw [ready.2.2]; exact a.output
  have r : (copiedRegion (pairSource first) 6).Valid := by rw [ready.2.1]; exact a.input
  have apart : (copiedRegion (pairTarget first) 6).Disjoint (copiedRegion (pairSource first) 6) := by
    rw [ready.2.1,ready.2.2]; exact a.separate
  have read (i : Fin 6) : first.mem.canRead (pairSource first+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true := by
    dsimp only [first]; rw [ready.1.mem,ready.2.1]; exact a.read i
  have write (i : Fin 6) : first.mem.canWrite (pairTarget first+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true := by
    dsimp only [first]; rw [ready.1.mem,ready.2.2]; exact a.write i
  change _ ++ decodedEvents _ first = _
  rw [copy_prefix_events first d r (.inr apart) read write 3 (by decide),
    ready.1.pc,ready.1.sp,ready.2.1,ready.2.2]
  rfl

theorem real_copy_linked {base : Address} {y : Bool} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 (realSite y)) (active : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (a : RealCopyAccess y s) :
    LinkedExecution (imageAt base) s (realEvents y s.pc s.sp) (realCopied y s) := by
  have reads : checked (realSite y) (copyReal y) = true := by cases y <;> decide +kernel
  obtain ⟨events,replay⟩ := fragment_replay reads pc loaded ((real_effect a).active.trans active)
  rw [replay.decoded_events,real_events a] at replay
  exact replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted reads)

end Crypto.BlsPsi.ARM64
