import Proofs.BlsMillerAdd.ARMCode
import Proofs.BlsMillerAdd.Staging
import Proofs.BlsG2Add.ARMResources

set_option autoImplicit false
set_option maxRecDepth 16000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.BlsMillerAdd.Image
open Crypto.BlsMiller (Layout)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (call_state addImm)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

def sumEntry (s : State) := execute sumCall (runDecoded sumArgs s)

theorem sum_entry (base : Word) (s : State) (initial : State)
    (p : Pointers (locations initial) s) (pc : s.pc = base + 360#64) :
    let t := sumEntry s
    let l := locations initial
    let a := BlsG2Add.ARM64.layout t
    t.pc = base + BitVec.ofInt 64 arm64G2AddDelta ∧ t.readReg64 .lr = base + 376#64 ∧
    a.first = l.work + 288#64 ∧ a.second = l.work ∧ a.destination = l.t ∧
    t.mem = s.mem ∧ t.status = s.status ∧ BlsG2Add.ARM64.stackRegion t = l.spill := by
  have work : s.regs.regs 23#5 = (locations initial).work := p.work
  have point : s.regs.regs 20#5 = (locations initial).t := p.point
  simp (config := {decide := true}) [sumEntry, sumArgs, sumCall, call_state, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    State.advancePC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, BlsG2Add.ARM64.layout,
    BlsG2Add.ARM64.stackRegion, work, point, p.sp, pc, BitVec.add_assoc, arm64G2AddDelta]
  simp [locations, BitVec.sub_sub]

#print axioms sum_entry

end Crypto.BlsMillerAdd.ARM64
