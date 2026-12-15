import Proofs.Secp256k1LiftX.ARMPrepare
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.LiftX.ARM64

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

open LiftXImage.ARM64 (mulTarget addTarget subTarget powTarget)

def targetOffset (i : CallIndex) : Nat :=
  match (plan i).op with
  | .field .mul => mulTarget
  | .field .add => addTarget
  | .field .sub => subTarget
  | .power => powTarget

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (call_state)

def branchOffset (i : CallIndex) : Nat := argumentOffset i + 16
def linkOffset (i : CallIndex) : Nat := branchOffset i + 4
def displacement (i : CallIndex) := BitVec.ofNat 64 (targetOffset i - branchOffset i)
def callInstruction (i : CallIndex) : Instr := .bl (displacement i)

theorem branch_link : ∀ i : CallIndex, atOffset (branchOffset i) = some (callInstruction i) := by decide +kernel

private theorem call_advance : ∀ i : CallIndex,
    BitVec.ofNat 64 (branchOffset i) + displacement i = BitVec.ofNat 64 (targetOffset i) := by decide +kernel

def entered (i : CallIndex) (s : State) := runDecoded [callInstruction i] (runDecoded (callArguments i) s)

structure EnteredCall (i : CallIndex) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (targetOffset i)
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (linkOffset i)
  left : t.readReg64 .x0 = slotAddress s (plan i).left
  right : t.readReg64 .x1 = argumentValue s (plan i).right
  constants : t.readReg64 .x2 = s.readReg64 .x28
  result : t.readReg64 .x3 = slotAddress s (plan i).result
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  tag : t.readReg64 .x21 = s.readReg64 .x21
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

private theorem branch_fields (s : State) (delta : BitVec 64) (register : BitVec 5) (other : register ≠ 30#5) :
    (runDecoded [.bl delta] s).readReg64 (.gpr register) = s.readReg64 (.gpr register) := by
  change (Crypto.ChaCha20.ARM64.execute (.bl delta) s).readReg64 (.gpr register) = _
  rw [call_state]
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.Reg.lr,
    Arm64.RegFile.read, Arm64.RegFile.write, other]

theorem enter_call_effect (i : CallIndex) (base : BitVec 64) (s : State)
    (start : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    EnteredCall i base s (entered i s) := by
  let args := runDecoded (callArguments i) s
  let jumped := runDecoded [.bl (displacement i)] args
  have e := prepare_arguments i s
  have argsPC : args.pc = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [e.pc,start,BitVec.add_assoc,branchOffset,BitVec.ofNat_add]
  have keep (r : BitVec 5) (other : r ≠ 30#5) := branch_fields args (displacement i) r other
  refine ⟨?_, ?_, (keep 0 (by decide)).trans e.left, (keep 1 (by decide)).trans e.right,
    (keep 2 (by decide)).trans e.constants, (keep 3 (by decide)).trans e.result,
    (keep 20 (by decide)).trans e.input, (keep 19 (by decide)).trans e.output,
    (keep 28 (by decide)).trans e.pool, (keep 21 (by decide)).trans e.tag,
    e.stack,e.memory,e.status⟩
  · change args.pc + displacement i = _
    rw [argsPC,BitVec.add_assoc,call_advance]
  · have lr : jumped.readReg64 .lr = args.pc + 4#64 := by
      change (Crypto.ChaCha20.ARM64.execute (.bl (displacement i)) args).readReg64 .lr = _
      simp [call_state, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
        Arm64.Reg.lr, Arm64.RegFile.read, Arm64.RegFile.write]
    change jumped.readReg64 .lr = _
    rw [lr,argsPC,BitVec.add_assoc,linkOffset,BitVec.ofNat_add]

end Crypto.Secp256k1.LiftX.ARM64
