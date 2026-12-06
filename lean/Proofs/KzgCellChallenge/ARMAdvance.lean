import Proofs.KzgCellChallenge.ARMControl

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def advance (loop : Loop) : List Instr :=
  [.addSubImm .W64 .ADD .x24 .x24 48 false,
   .addSubImm .W64 .ADD .x25 .x25 1 false,
   .b (match loop with | .commitments => -48#64 | .cells => -108#64)]

theorem exact_advances (image : Image) :
    decodeRange image 168 3 = some (advance .commitments) ∧
    decodeRange image 284 3 = some (advance .cells) := by
  cases image <;> decide +kernel

structure Advanced (loop : Loop) (s t : State) : Prop where
  cursor : t.readReg64 .x24 = s.readReg64 .x24 + 48#64
  index : t.readReg64 .x25 = s.readReg64 .x25 + 1#64
  preserved : ∀ r : Reg, r ≠ .x24 → r ≠ .x25 → t.readReg64 r = s.readReg64 r
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + (match loop with | .commitments => -40#64 | .cells => -100#64)
  memory : t.mem = s.mem

set_option maxRecDepth 8192 in
theorem advance_effect (loop : Loop) (s : State) :
    Advanced loop s (runDecoded (advance loop) s) := by
  cases loop <;> constructor
  all_goals try (solve | simp [advance, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      State.setPC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc])
  all_goals intro r hc hi
  all_goals cases r <;> simp_all [advance, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.ARM64
