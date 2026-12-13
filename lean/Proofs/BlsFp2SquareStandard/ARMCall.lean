import Proofs.BlsFp2SquareStandard.ARMLinked

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.BlsFp2SquareStandard.Image (arm64Instructions)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted callerLeave addImm)

def setupOffset : Site → Nat
  | .sum => 40 | .difference => 56 | .cross => 72 | .real => 88 | .imaginary => 104

def stateArgs (site : Site) (s : Arm64.State) := runDecoded (arguments site) s

def entered (site : Site) (s : Arm64.State) := execute (call site) (stateArgs site s)

def operationImage : Operation → Image
  | .add => .addition
  | .subtract => .subtract
  | .multiply => .multiply

theorem call_target (op : Operation) (base : Word) :
    ((operationImage op).program base).base = base + BitVec.ofInt 64 op.armDelta := by
  cases op <;> rfl

theorem fragments (site : Site) :
    checkStraightLine (routineImage arm64Instructions) (setupOffset site) (arguments site) = true := by
  cases site <;> decide +kernel

theorem wrapper_fragments :
    checkStraightLine (routineImage arm64Instructions) 0 capture = true ∧
    checkStraightLine (routineImage arm64Instructions) 120 (callerLeave 192) = true := by
  decide +kernel

theorem arguments_pc (site : Site) (s : Arm64.State) :
    (stateArgs site s).pc = s.pc + 12#64 := by
  cases site <;>
    simp (config := {decide := true}) [stateArgs, arguments, Site.arguments, addressBase, offset, runDecoded,
      addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc] <;> rfl

theorem call_pc (base : Word) (site : Site) {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    (stateArgs site s).pc = base + BitVec.ofNat 64 site.armOffset := by
  rw [arguments_pc, pc, BitVec.add_assoc]
  cases site <;> rfl

theorem call_link (base : Word) (site : Site) {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    (entered site s).pc = ((operationImage site.op).program base).base ∧
      (entered site s).readReg64 .lr = base + BitVec.ofNat 64 (site.armOffset + 4) := by
  have cursor := call_pc base site pc
  have reconstruct :
      BitVec.ofNat 64 site.armOffset +
        BitVec.ofInt 64 (site.op.armDelta - site.armOffset) = BitVec.ofInt 64 site.op.armDelta := by
    cases site <;> decide +kernel
  rw [entered, call, Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, ?_⟩
  · change (stateArgs site s).pc + _ = _
    rw [cursor, call_target, BitVec.add_assoc, reconstruct]
  · change ((stateArgs site s).writeReg64 .lr ((stateArgs site s).pc + 4#64)).readReg64 .lr = _
    simp (config := {decide := true}) [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr, cursor, BitVec.ofNat_add, BitVec.add_assoc]

theorem recurse_load {program other : Arm64.Program} {s t : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation}
    (run : Crypto.Poly1305.ARM64.Replay program s code obs t)
    (allowed : code.all Crypto.Poly1305.ARM64.localInstruction = true)
    (loaded : other.CodeLoaded s.mem) : other.CodeLoaded t.mem := by
  induction run with
  | nil => exact loaded
  | @step cpu _ instruction _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih allowed.2 (Crypto.Poly1305.ARM64.local_codeLoaded instruction allowed.1 cpu loaded)

end Crypto.BlsFp2SquareStandard.ARM64
