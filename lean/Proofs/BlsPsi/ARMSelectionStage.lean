import Proofs.BlsPsi.ARMSelectTrace
import Proofs.BlsPsi.ARMNormalizeSetup
import Proofs.BlsPsi.ARMInvocation
import Proofs.BlsFp2Inverse.ARMLinked

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsPsi2 (stateArea readCoordinate readState coordinateArea)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)

def selectSetupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
    ⟨pc+8#64,pc+12#64,sp,sp,[]⟩,⟨pc+12#64,pc+16#64,sp,sp,[]⟩]

private theorem select_setup_events (s : State) : decodedEvents selectArgs s = selectSetupEvents s.pc s.sp := by
  simp [selectArgs,selectSetupEvents,decodedEvents,instructionObservation,dataAccesses,addImm,
    Crypto.BlsFp12Conjugate.ARM64.move,execInstWithSvc,execLogicalShift,execMoveWide,evalLogical,shiftVal,shift64,
    execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem select_setup_linked {base : Address} {s : State} (pc : s.pc = base+316#64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (selectSetupEvents s.pc s.sp) (selectReady s) := by
  have dec : checked 316 selectArgs = true := by decide +kernel
  obtain ⟨events,path⟩ := fragment_replay dec pc loaded ((select_arguments s).live.trans live)
  rw [path.decoded_events,select_setup_events] at path
  exact replay_linked (routine := Image.wrapper) path (checkStraightLine_permitted dec)

theorem select_access {base : Address} (c : Invocation base) {s : State} {past}
    (path : LinkedExecution (imageAt base) c.cpu past s)
    (sp : s.sp = c.cpu.sp-384#64) (old : s.readReg64 .x13 = c.cpu.readReg64 .x0)
    (candidate : s.readReg64 .x14 = s.sp) (result : s.readReg64 .x16 = c.cpu.readReg64 .x1) :
    RegionPermits s := by
  have outRegion : copiedRegion (s.readReg64 .x16) 36 = resultArea c.cpu := by rw [result]; rfl
  have inRegion : copiedRegion (s.readReg64 .x13) 36 = pointArea c.cpu := by rw [old]; rfl
  have workRegion : copiedRegion (s.readReg64 .x14) 36 = scratch c.cpu := by rw [candidate,sp,scratch_shape]; rfl
  refine ⟨outRegion.symm ▸ c.resultValid,workRegion.symm ▸ scratch_valid c,inRegion.symm ▸ c.pointValid,?_,?_,?_,?_,?_⟩
  · rw [outRegion,workRegion]
    exact fun p both => c.stackResult p ⟨scratch_inside c both.2,both.1⟩
  · rw [outRegion,inRegion]
    exact c.resultPoint
  · intro i n
    exact caller_region_read _ _ (inRegion.symm ▸ c.pointValid) (fun p h =>
      keeps_read path p 1 (c.readPoint p (inRegion ▸ h))) _ _ (by change 8 * i + 8 ≤ 288; omega)
  · intro i n
    exact caller_region_read _ _ (workRegion.symm ▸ scratch_valid c) (fun p h =>
      keeps_read path p 1 (c.readStack p (scratch_inside c (workRegion ▸ h)))) _ _ (by change 8 * i + 8 ≤ 288; omega)
  · intro i n
    exact caller_region_write _ _ (outRegion.symm ▸ c.resultValid) (fun p h =>
      keeps_write path p 1 (c.writeResult p (outRegion ▸ h))) _ _ (by change 8 * i + 8 ≤ 288; omega)

private theorem copied_field (m : Arm64.Memory) (dst src : Address) (i : Nat) (limit : i+6 ≤ 36) :
    readWords (copyWords m dst src 36) (dst+BitVec.ofNat 64 (8 * i)) =
      readWords m (src+BitVec.ofNat 64 (8 * i)) := by
  have limb (j : Nat) (f : j < 6) :
      (copyWords m dst src 36).read64 (dst+BitVec.ofNat 64 (8 * i)+BitVec.ofNat 64 (8 * j)) =
        m.read64 (src+BitVec.ofNat 64 (8 * i)+BitVec.ofNat 64 (8 * j)) := by
    simp only [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add]
    exact copied_word m dst src 36 (i + j) (by omega) (by decide)
  have zero := limb 0 (by decide)
  simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl,BitVec.add_zero] at zero
  have step (k : Nat) (off : Address) (f : k < 6) (num : off = BitVec.ofNat 64 (8 * k)) :
      (copyWords m dst src 36).read64 (dst+BitVec.ofNat 64 (8 * i)+off) =
        m.read64 (src+BitVec.ofNat 64 (8 * i)+off) := num.symm ▸ limb k f
  unfold readWords
  rw [zero,step 1 (8 : Address) (by decide) rfl,step 2 (16 : Address) (by decide) rfl,step 3 (24 : Address) (by decide) rfl,
    step 4 (32 : Address) (by decide) rfl,step 5 (40 : Address) (by decide) rfl]

theorem copy_result_state (m : Arm64.Memory) (dst src : Address) :
    readState (copyWords m dst src 36) dst = readState m src := by
  let n := copyWords m dst src 36
  have offset (j : Nat) (bytes : Address) (fit : j+6 ≤ 36) (eq : bytes = BitVec.ofNat 64 (8 * j)) :
      readWords n (dst+bytes) = readWords m (src+bytes) := eq.symm ▸ copied_field m dst src j fit
  have coord0 (a : Address) : (coordinateArea a 0).base = a := by
    change a+0#64 = a; exact BitVec.add_zero a
  have coord1 (a : Address) : (coordinateArea a 1).base = a+96#64 := rfl
  have coord2 (a : Address) : (coordinateArea a 2).base = a+192#64 := rfl
  unfold readState
  rw [coord0,coord1,coord2,coord0,coord1,coord2]
  change (readCoordinate n dst, readCoordinate n (dst+96#64), readCoordinate n (dst+192#64)) = _
  simp only [readCoordinate,readFp2,BitVec.add_assoc]
  rw [show 96#64+48#64 = 144#64 from rfl,show 192#64+48#64 = 240#64 from rfl]
  have zero := offset 0 0#64 (by decide) rfl
  simp only [BitVec.add_zero] at zero
  rw [zero,offset 6 48#64 (by decide) rfl,offset 12 96#64 (by decide) rfl,
    offset 18 144#64 (by decide) rfl,offset 24 192#64 (by decide) rfl,offset 30 240#64 (by decide) rfl]

end Crypto.BlsPsi.ARM64
