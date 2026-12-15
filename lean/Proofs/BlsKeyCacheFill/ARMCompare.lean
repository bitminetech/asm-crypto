import Proofs.BlsKeyCacheFill.ARMStatus

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm run_append)
open Arm64 (State)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

structure Compared (s t : State) (lo hi acc : Word) (n : Word) : Prop where
  pc : t.pc = s.pc + n
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  keys : t.readReg64 .x19 = s.readReg64 .x19
  index : t.readReg64 .x20 = s.readReg64 .x20
  bound : t.readReg64 .x21 = s.readReg64 .x21
  cache : t.readReg64 .x22 = s.readReg64 .x22
  key : t.readReg64 .x23 = s.readReg64 .x23
  entry : t.readReg64 .x24 = s.readReg64 .x24
  lhs : t.readReg64 .x13 = lo
  rhs : t.readReg64 .x14 = hi
  diff : t.readReg64 .x15 = acc

theorem compare_initial (s : State) :
    Compared s (runDecoded compareStart s) (s.readReg64 .x24+8#64) (s.readReg64 .x23) 0#64 12#64 := by
  constructor <;> simp (config := {decide := true}) [compareStart,runDecoded,addImm,
    Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,BitVec.add_assoc,addWithCarry64_add]

def compareTwo (m : Arm64.Memory) (lo hi acc : Word) :=
  acc ||| (m.read64 lo ^^^ m.read64 hi) ||| (m.read64 (lo+8#64) ^^^ m.read64 (hi+8#64))

theorem compare_pair (s : State)
    (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true) :
    Compared s (runDecoded comparePair s) (s.readReg64 .x13 + 16#64) (s.readReg64 .x14 + 16#64)
      (compareTwo s.mem (s.readReg64 .x13) (s.readReg64 .x14) (s.readReg64 .x15)) 24#64 := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at a b c d
  constructor <;> simp (config := {decide := true}) [comparePair,compareTwo,runDecoded,Arm64.execInstWithSvc,
    Arm64.execLdp,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,Arm64.Memory.readSized,BitVec.add_assoc,a,b,c,d]

end Crypto.BlsKeyCacheFill.ARM64
