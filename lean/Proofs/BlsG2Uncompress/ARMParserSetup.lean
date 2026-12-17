import Proofs.BlsG2Uncompress.ARMEntry

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add runDecoded)
open Crypto.Poly1305.ARM64 (addImm)

def parserSetup (high : Bool) : List Instr :=
  [addImm .x0 .sp (if high then 288 else 336), addImm .x1 .sp (if high then 48 else 0)]

theorem parser_setup_code : prepareHigh.drop 17 = parserSetup true ∧ prepareLow = parserSetup false := by
  decide +kernel

structure ParserSetup (high : Bool) (s t : State) : Prop where
  source : t.readReg64 .x0 = s.sp + (if high then 288#64 else 336#64)
  destination : t.readReg64 .x1 = s.sp + (if high then 48#64 else 0#64)
  stack : t.sp = s.sp
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  header : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  live : t.status = s.status
  pc : t.pc = s.pc + 8#64

theorem parser_setup_effect (high : Bool) (s : State) :
    ParserSetup high s (runDecoded (parserSetup high) s) := by
  cases high <;> constructor <;>
    simp (config := {decide := true}) [parserSetup, addImm, runDecoded, execInstWithSvc, execAddSubImm,
      evalAddSub, addWithCarry64_add, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

#print axioms parser_setup_code
#print axioms parser_setup_effect

end Crypto.BlsG2Uncompress.ARM64
