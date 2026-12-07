import Proofs.BlsPsi.ARMArguments
import Proofs.BlsPsi.ARMConjugateCopy
import Proofs.BlsPsi.ARMInvocation

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget Copied)
open Crypto.BlsPsi2.ARM64 (PlatformFrame platform_of_x18)

def multiplierReady (s : State) := runDecoded multiplierSetup s

theorem multiplier_ready {base : Address} (s : State) (atSite : s.pc = base+140#64) :
    (multiplierReady s).readReg64 .x21 = (multipliersArea base).base ∧
    (multiplierReady s).pc = base+144#64 ∧
    (multiplierReady s).mem = s.mem ∧ (multiplierReady s).sp = s.sp ∧
    (multiplierReady s).status = s.status := by
  simp (config := {decide := true}) [multiplierReady,multiplierSetup,runDecoded,execInstWithSvc,
    State.setPC,State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    Reg.x21,atSite,multipliersArea,childBase,BitVec.add_assoc]
  all_goals rfl

def coordinateOffset (y : Bool) : Address := if y then 96#64 else 0#64

def coordinateCopyArgs (y : Bool) : List Instr :=
  [addImm .x11 .sp (if y then 96 else 0),addImm .x12 .sp 192]

def realCopyReady (y : Bool) (s : State) := runDecoded (coordinateCopyArgs y) s

theorem real_copy_ready (y : Bool) (s : State) :
    PureArguments s (realCopyReady y s) 8#64 ∧
    pairSource (realCopyReady y s) = s.sp+coordinateOffset y ∧
    pairTarget (realCopyReady y s) = s.sp+192#64 := by
  have shape : realCopyReady y s = execute (addImm .x12 .sp 192)
    (execute (addImm .x11 .sp (if y then 96 else 0)) s) := rfl
  rw [shape,add_arg,add_arg]
  constructor
  · constructor <;> simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,BitVec.add_assoc] <;> rfl
  · cases y <;> simp (config := {decide := true}) [pairSource,pairTarget,coordinateOffset,State.advancePC,
      State.readReg64,State.writeReg64,RegFile.read,RegFile.write,BitVec.add_assoc] <;> rfl

def realCopied (y : Bool) (s : State) := runDecoded (copyReal y) s

structure CoordinateCopy (y : Bool) (s t : State) : Prop where
  pc : t.pc = s.pc+32#64
  sp : t.sp = s.sp
  mem : t.mem = copyWords s.mem (s.sp+192#64) (s.sp+coordinateOffset y) 6
  active : t.status = s.status
  platform : PlatformFrame s t
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  constant : t.readReg64 .x21 = s.readReg64 .x21
  mask : t.readReg64 .x22 = s.readReg64 .x22

private theorem copy_parts (y : Bool) :
    copyReal y = coordinateCopyArgs y ++ (List.replicate 3 copyPair).flatten := by cases y <;> rfl

private def keepCoordinate (r : Nat) : Bool := r == 18 || r == 20 || r == 21 || r == 22

set_option maxRecDepth 18000 in
theorem real_copied (y : Bool) (s : State)
    (dest : (copiedRegion (s.sp+192#64) 6).Valid)
    (src : (copiedRegion (s.sp+coordinateOffset y) 6).Valid)
    (distinct : (copiedRegion (s.sp+192#64) 6).Disjoint (copiedRegion (s.sp+coordinateOffset y) 6))
    (read : ∀ i : Fin 6, s.mem.canRead (s.sp+coordinateOffset y+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.sp+192#64+BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true) :
    CoordinateCopy y s (realCopied y s) := by
  let first := realCopyReady y s
  have ready := real_copy_ready y s
  have copy : Copied first (realCopied y s) 3 := by
    rw [realCopied,copy_parts,run_append]
    apply copy_real_prefix
    · rw [ready.2.2]; exact dest
    · rw [ready.2.1]; exact src
    · rw [ready.2.1,ready.2.2]; exact .inr distinct
    · intro i
      change first.mem.canRead (pairSource first + BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true
      dsimp only [first]
      rw [ready.1.mem,ready.2.1]
      exact read i
    · intro i
      change first.mem.canWrite (pairTarget first + BitVec.ofNat 64 (Nat.mul 8 (Fin.val i))) 8 = true
      dsimp only [first]
      rw [ready.1.mem,ready.2.2]
      exact write i
    · decide
  have preserved : Crypto.AES128CTR.ARM64.RegisterFrame keepCoordinate s (realCopied y s) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame _ (copyReal y) s (by cases y <;> decide +kernel)
  refine ⟨?_,copy.stack.trans ready.1.sp,?_,copy.live.trans ready.1.active,?_,?_,
    copy.dstSaved.trans ready.1.output,?_,?_⟩
  · rw [copy.pc,ready.1.pc,BitVec.add_assoc]
    rfl
  · rw [copy.memory,ready.1.mem,ready.2.1,ready.2.2]
  · exact platform_of_x18 (preserved.regs 18#5 (by decide)) preserved.vectors
      preserved.fpsr preserved.threadPointer
  · exact preserved.regs 20#5 (by decide)
  · exact preserved.regs 21#5 (by decide)
  · exact preserved.regs 22#5 (by decide)

end Crypto.BlsPsi.ARM64
