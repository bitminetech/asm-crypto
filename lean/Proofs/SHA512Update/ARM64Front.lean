import Proofs.SHA512Blocks.ARM64UpdatePrelude

namespace Crypto.SHA512Update.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay updateFrontCode updateFrontCodeAt)

abbrev code := updateFrontCodeAt 88#64
abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.update
abbrev program := Crypto.SHA512Blocks.ARM64.Caller.update

def front (s : Arm64.State) := runDecoded code s

def oldCount (s : Arm64.State) := s.mem.read64 (s.readReg64 .x0 + 64#64)
def messageCount (s : Arm64.State) := s.mem.read64 (s.readReg64 .x1 + 16#64)
def messageStart (s : Arm64.State) := s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64)
def fill (s : Arm64.State) := oldCount s &&& 127#64

structure FrontGrants (s : Arm64.State) : Prop where
  offsetRead : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  lengthRead : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true
  countRead : s.mem.canRead (s.readReg64 .x0 + 64#64) 8 = true
  countWrite : s.mem.canWrite (s.readReg64 .x0 + 64#64) 8 = true

structure FrontResult (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x0 + 64#64) (oldCount s + messageCount s)
  source : out.readReg64 .x20 = messageStart s
  remaining : out.readReg64 .x21 = messageCount s
  filled : out.readReg64 .x22 = fill s
  context : out.readReg64 .x19 = s.readReg64 .x0
  stack : out.sp = s.sp
  cursor : out.pc = s.pc + if fill s = 0#64 then 120#64 else 36#64
  status : out.status = s.status

theorem front_checked : checkStraightLine program 28 code = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem front_effect (s : Arm64.State) (grants : FrontGrants s) : FrontResult s (front s) := by
  obtain ⟨off, len, count, write⟩ := grants
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at off len count write
  constructor <;>
    simp (config := {decide := true}) [front, code, oldCount, messageCount, messageStart, fill,
      updateFrontCodeAt, updateFrontCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, addWithCarry64_add,
      off, len, count, write, BitVec.add_assoc]
  all_goals split <;> rfl

theorem front_replay {base : Word} (s : Arm64.State) (grants : FrontGrants s)
    (entry : s.pc = base + 28#64) (image : (program base).CodeLoaded s.mem)
    (alive : s.status = .Running) : FinalReplay bytes base s (front s) :=
  FinalReplay.fragment front_checked entry image ((front_effect s grants).status.trans alive)

end Crypto.SHA512Update.ARM64
