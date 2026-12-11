import Proofs.Ed25519PointEncode.X86PowerArguments

namespace Crypto.Ed25519.PointEncode.X86_64

open X86

inductive FieldStage where
  | multiplyX
  | multiplyY
  | freezeX
  | freezeY

def FieldStage.arguments : FieldStage → List Instr
  | .multiplyX => encodeXArgs
  | .multiplyY => encodeYArgs
  | .freezeX => encodeFreezeXArgs
  | .freezeY => encodeFreezeYArgs

def FieldStage.argumentBytes : FieldStage → Val
  | .multiplyX => 11#64
  | .multiplyY => 12#64
  | .freezeX => 8#64
  | .freezeY => 10#64

def FieldStage.left (s : Cpu) : FieldStage → Val
  | .multiplyX => s.regs.get .rbp
  | .multiplyY => s.regs.get .rbp + 32#64
  | .freezeX => s.regs.get .rsp + 32#64
  | .freezeY => s.regs.get .rsp + 64#64

def FieldStage.right (s : Cpu) : FieldStage → Val
  | .freezeY => s.regs.get .rsp + 32#64
  | _ => s.regs.get .rsp

structure FieldArguments (stage : FieldStage) (s out : Cpu) : Prop where
  left : out.regs.get .rdi = stage.left s
  right : out.regs.get .rsi = stage.right s
  destinationX : stage = .multiplyX → out.regs.get .rdx = s.regs.get .rsp + 32#64
  destinationY : stage = .multiplyY → out.regs.get .rdx = s.regs.get .rsp + 64#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  point : out.regs.get .rbp = s.regs.get .rbp
  output : out.regs.get .rbx = s.regs.get .rbx
  pc : out.rip = s.rip + stage.argumentBytes
  live : out.ms = none
  memory : out.mem = s.mem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem FieldStage.argumentEffect (stage : FieldStage) (s : Cpu) (live : s.ms = none) :
    FieldArguments stage s (run stage.arguments s) := by
  cases stage
  case multiplyX =>
    change FieldArguments .multiplyX s (step (encoderMov .rsi .rsp)
      (step (encoderMov .rdi .rbp) (step (encoderLea .rdx .rsp 32 5) s)))
    rw [argumentAddress s .rdx .rsp 32 5 live, argumentMove _ .rdi .rbp (by exact live),
      argumentMove _ .rsi .rsp (by exact live)]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
      FieldStage.left, FieldStage.right, FieldStage.argumentBytes, BitVec.add_assoc, live]
  case multiplyY =>
    change FieldArguments .multiplyY s (step (encoderMov .rsi .rsp)
      (step (encoderLea .rdi .rbp 32 4) (step (encoderLea .rdx .rsp 64 5) s)))
    rw [argumentAddress s .rdx .rsp 64 5 live, argumentAddress _ .rdi .rbp 32 4 (by exact live),
      argumentMove _ .rsi .rsp (by exact live)]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
      FieldStage.left, FieldStage.right, FieldStage.argumentBytes, BitVec.add_assoc, live]
  case freezeX =>
    change FieldArguments .freezeX s (step (encoderMov .rsi .rsp) (step (encoderLea .rdi .rsp 32 5) s))
    rw [argumentAddress s .rdi .rsp 32 5 live, argumentMove _ .rsi .rsp (by exact live)]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
      FieldStage.left, FieldStage.right, FieldStage.argumentBytes, BitVec.add_assoc, live]
  case freezeY =>
    change FieldArguments .freezeY s (step (encoderLea .rsi .rsp 32 5) (step (encoderLea .rdi .rsp 64 5) s))
    rw [argumentAddress s .rdi .rsp 64 5 live, argumentAddress _ .rsi .rsp 32 5 (by exact live)]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
      FieldStage.left, FieldStage.right, FieldStage.argumentBytes, BitVec.add_assoc, live]

end Crypto.Ed25519.PointEncode.X86_64
