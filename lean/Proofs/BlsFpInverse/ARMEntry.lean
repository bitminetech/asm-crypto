import Proofs.BlsFpInverse.ImageFacts
import Proofs.BlsFpCanonical.ARMEntry
import Proofs.BlsFpPow.ARMAuthority

namespace Crypto.BlsFpInverse.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode)

abbrev Address := BitVec 64

def exponentAt (base : Address) : Address := base + BitVec.ofNat 64 arm64ExponentDelta
def powAt (base : Address) : Address := base + BitVec.ofInt 64 arm64PowDelta

def wrapperCode : List Instr :=
  (arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk).getD []

def enter : List Instr := wrapperCode.take 11

def setup : List Instr :=
  [.logicalShift .W64 .ORR .x3 .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x3 .LSL 0,
   .adr false .x2 (BitVec.ofNat 64 (arm64ExponentDelta - arm64ExponentSite))]

theorem entry_shape : enter = saveCode 96#64 ++ setup := by decide +kernel

def prepared (s : State) : State :=
  enteredState s 96#64
    |>.writeReg64 .x3 (s.readReg64 .x0)
    |>.writeReg64 .x0 (s.readReg64 .x1)
    |>.writeReg64 .x1 (s.readReg64 .x0)
    |>.writeReg64 .x2 (exponentAt s.pc)
    |>.setPC (s.pc + 44#64)

structure EntryGrants (s : State) : Prop where
  aligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem entry_effect (s : State) (grants : EntryGrants s) :
    runDecoded enter s = prepared s := by
  rw [entry_shape, run_append, enter_code _ _ grants.aligned grants.savedAligned grants.saved]
  simp (config := {decide := true}) [prepared, setup, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc,
    enteredState, exponentAt, arm64ExponentDelta, arm64ExponentSite, State.setMem]

def powerCall : Instr := .bl (BitVec.ofInt 64 (arm64PowDelta - arm64CallSite))

theorem call_shape : wrapperCode[11]? = some powerCall := by decide +kernel

end Crypto.BlsFpInverse.ARM64
