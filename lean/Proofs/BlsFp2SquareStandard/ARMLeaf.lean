import Proofs.BlsFp2SquareStandard.ARMLinked
import Proofs.BlsFp2SquareStandard.Storage
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsFpMul.ARMStandardSerial

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp2Mul (FieldWrite fieldValue fieldRegion)

def leafCode : Operation → List Arm64.Instr
  | .add => Crypto.BlsFpAdd.ARM64.Standard.fullCode
  | .subtract => Crypto.BlsFpSub.ARM64.Standard.fullCode
  | .multiply => Crypto.BlsFpMul.ARM64.stagedCode

def opImage : Operation → Image
  | .add => .addition
  | .subtract => .subtract
  | .multiply => .multiply

def leafBytes : Operation → List (Array UInt8)
  | .add => Crypto.BlsFpAdd.StandardImage.arm64Instructions
  | .subtract => Crypto.BlsFpSub.StandardImage.arm64Instructions
  | .multiply => Crypto.BlsFpMul.Standard.arm64Instructions

def backing (op : Operation) (s : Arm64.State) :=
  match op with
  | .add | .subtract => s.mem
  | .multiply => Crypto.BlsFpMul.ARM64.frameMemory s

theorem checked_leaf (op : Operation) :
    checkStraightLine (routineImage (leafBytes op)) 0 (leafCode op) = true := by
  cases op
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem defines_leaf (base : Word) (op : Operation) :
    (opImage op).program base = routineImage (leafBytes op) (base + BitVec.ofInt 64 op.armDelta) := by
  cases op <;> rfl

structure NativeScalar (op : Operation) (s t : Arm64.State) where
  word : Words
  memory : t.mem = writeWords (backing op s) (s.readReg64 .x2) word
  stored : FieldWrite (backing op s) t.mem (s.readReg64 .x2) word
  numeric : word.value = op.compute (fieldValue s.mem (s.readReg64 .x0)) (fieldValue s.mem (s.readReg64 .x1))
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = s.status
  status : t.readReg64 .x0 = 0
  outReg : t.readReg64 .x19 = s.readReg64 .x19
  inReg : t.readReg64 .x20 = s.readReg64 .x20

set_option maxRecDepth 17000 in
theorem add_native (s : Arm64.State)
    (ops : Crypto.BlsFpAdd.ARM64.Standard.Operands
      (runDecoded Crypto.BlsFpAdd.ARM64.Standard.entryMoves s))
    (left : fieldValue s.mem (s.readReg64 .x0) < modulus)
    (right : fieldValue s.mem (s.readReg64 .x1) < modulus)
    (valid : (fieldRegion (s.readReg64 .x2)).Valid) :
    Nonempty (NativeScalar .add s (runDecoded (leafCode .add) s)) := by
  have h := Crypto.BlsFpAdd.residues_reference (readWords s.mem (s.readReg64 .x0))
    (readWords s.mem (s.readReg64 .x1)) left right
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at h
  obtain ⟨written, pc, sp, live, status⟩ := Crypto.BlsFpAdd.ARM64.Standard.entry_serial s ops
  have regs := decoded_register_frame (fun i => i == 19 || i == 20) (leafCode .add) s (by decide +kernel)
  refine ⟨⟨_, written, ?_, h, pc, sp, live, status, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide)⟩⟩
  change FieldWrite s.mem (runDecoded Crypto.BlsFpAdd.ARM64.Standard.fullCode s).mem (s.readReg64 .x2) _
  rw [written]
  exact FieldWrite.of_store _ _ _ valid

set_option maxRecDepth 17000 in
theorem sub_native (s : Arm64.State)
    (ops : Crypto.BlsFpSub.ARM64.Standard.Operands
      (runDecoded Crypto.BlsFpSub.ARM64.Standard.entryMoves s))
    (left : fieldValue s.mem (s.readReg64 .x0) < modulus)
    (right : fieldValue s.mem (s.readReg64 .x1) < modulus)
    (valid : (fieldRegion (s.readReg64 .x2)).Valid) :
    Nonempty (NativeScalar .subtract s (runDecoded (leafCode .subtract) s)) := by
  have h := Crypto.BlsFpSub.residues_reference (readWords s.mem (s.readReg64 .x0))
    (readWords s.mem (s.readReg64 .x1)) left right
  rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words] at h
  obtain ⟨written, pc, sp, live, status⟩ := Crypto.BlsFpSub.ARM64.Standard.entry_serial s ops
  have regs := decoded_register_frame (fun i => i == 19 || i == 20) (leafCode .subtract) s (by decide +kernel)
  refine ⟨⟨_, written, ?_, h, pc, sp, live, status, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide)⟩⟩
  change FieldWrite s.mem (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode s).mem (s.readReg64 .x2) _
  rw [written]
  exact FieldWrite.of_store _ _ _ valid

set_option maxRecDepth 17000 in
theorem mul_native (s : Arm64.State) (ops : Crypto.BlsFpMul.ARM64.StagedOperands s)
    (valid : (fieldRegion (s.readReg64 .x2)).Valid) :
    Nonempty (NativeScalar .multiply s (runDecoded (leafCode .multiply) s)) := by
  obtain ⟨word, numeric, memory, pc, sp, live, status, outReg, inReg, _, _⟩ :=
    Crypto.BlsFpMul.ARM64.staged_serial s ops
  refine ⟨⟨word, memory, ?_, numeric, pc, sp, live, status, outReg, inReg⟩⟩
  change FieldWrite (Crypto.BlsFpMul.ARM64.frameMemory s)
    (runDecoded Crypto.BlsFpMul.ARM64.stagedCode s).mem (s.readReg64 .x2) word
  rw [memory]
  exact FieldWrite.of_store _ _ _ valid

theorem replay_leaf {base : Word} {s : Arm64.State} (op : Operation)
    (pc : s.pc = ((opImage op).program base).base)
    (loaded : ((opImage op).program base).CodeLoaded s.mem)
    (running : (runDecoded (leafCode op) s).status = .Running) :
    ∃ events, Replay ((opImage op).program base) s (leafCode op) events (runDecoded (leafCode op) s) ∧
      Path base s events (runDecoded (leafCode op) s) := by
  have localCode := checkStraightLine_permitted (checked_leaf op)
  have raw := loaded
  rw [defines_leaf] at raw pc
  obtain ⟨events, run⟩ := fragment_replay (checked_leaf op) (by simpa using pc) raw running
  have linked : Replay ((opImage op).program base) s (leafCode op) events (runDecoded (leafCode op) s) := by
    rw [defines_leaf]
    exact run
  exact ⟨events, linked, replay_linked linked localCode⟩

end Crypto.BlsFp2SquareStandard.ARM64
