import Proofs.BlsFp2Square.ARMLinked
import Proofs.BlsFp2Square.Storage
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsFpMul.ARMSerial
import Proofs.BlsFp2MulNr.ARMPrepare

namespace Crypto.BlsFp2Square.ARM64

open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp2Mul (FieldWrite fieldValue fieldRegion)

def leafCode : Operation → List Arm64.Instr
  | .add => Crypto.BlsFpAdd.ARM64.code
  | .subtract => Crypto.BlsFpSub.ARM64.code
  | .multiply => Crypto.BlsFpMul.ARM64.code

def opImage : Operation → Image
  | .add => .addition
  | .subtract => .subtract
  | .multiply => .multiply

def leafBytes : Operation → List (Array UInt8)
  | .add => Crypto.BlsFpAdd.arm64Instructions
  | .subtract => Crypto.BlsFpSub.arm64Instructions
  | .multiply => Crypto.BlsFpMul.arm64Instructions

def backing (op : Operation) (s : Arm64.State) :=
  match op with
  | .add | .subtract => s.mem
  | .multiply => Crypto.BlsFpMul.ARM64.frameMemory s

theorem checked_leaf (op : Operation) :
    checkStraightLine (routineImage (leafBytes op)) 0 (leafCode op) = true := by
  cases op
  · decide +kernel
  · decide +kernel
  · exact Crypto.BlsFpMul.ARM64.image_decodes

theorem defines_leaf (base : Word) (op : Operation) :
    (opImage op).program base = routineImage (leafBytes op) (base + BitVec.ofInt 64 op.armDelta) := by
  cases op <;> rfl

structure NativeScalar (op : Operation) (s t : Arm64.State) where
  word : Words
  memory : t.mem = writeWords (backing op s) (s.readReg64 .x0) word
  stored : FieldWrite (backing op s) t.mem (s.readReg64 .x0) word
  numeric : word.value = op.compute (fieldValue s.mem (s.readReg64 .x1)) (fieldValue s.mem (s.readReg64 .x2))
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = s.status
  outReg : t.readReg64 .x19 = s.readReg64 .x19
  inReg : t.readReg64 .x20 = s.readReg64 .x20

set_option maxRecDepth 17000 in
theorem add_native (s : Arm64.State) (ops : Crypto.BlsFpAdd.ARM64.Operands s)
    (valid : (fieldRegion (s.readReg64 .x0)).Valid) : Nonempty (NativeScalar .add s (runDecoded (leafCode .add) s)) := by
  have h := Crypto.BlsFpAdd.residues_reference (readWords s.mem (s.readReg64 .x1))
    (readWords s.mem (s.readReg64 .x2)) ops.leftCanonical ops.rightCanonical
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at h
  obtain ⟨written, pc, sp, live⟩ := Crypto.BlsFpAdd.ARM64.serial s ops
  have regs := Crypto.BlsFp2MulNr.ARM64.add_registers s
  refine ⟨⟨_, written, ?_, h, pc, sp, live, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide)⟩⟩
  change FieldWrite s.mem (Crypto.BlsFpAdd.ARM64.execute s).mem (s.readReg64 .x0) _
  rw [written]
  exact FieldWrite.of_store _ _ _ valid

set_option maxRecDepth 17000 in
theorem sub_native (s : Arm64.State) (ops : Crypto.BlsFpSub.ARM64.Operands s)
    (left : fieldValue s.mem (s.readReg64 .x1) < modulus) (right : fieldValue s.mem (s.readReg64 .x2) < modulus)
    (valid : (fieldRegion (s.readReg64 .x0)).Valid) : Nonempty (NativeScalar .subtract s (runDecoded (leafCode .subtract) s)) := by
  have h := Crypto.BlsFpSub.residues_reference (readWords s.mem (s.readReg64 .x1))
    (readWords s.mem (s.readReg64 .x2)) left right
  rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words] at h
  obtain ⟨written, pc, sp, live⟩ := Crypto.BlsFpSub.ARM64.serial s ops
  have regs := Crypto.BlsFp2MulNr.ARM64.sub_registers s
  refine ⟨⟨_, written, ?_, h, pc, sp, live, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide)⟩⟩
  change FieldWrite s.mem (Crypto.BlsFpSub.ARM64.execute s).mem (s.readReg64 .x0) _
  rw [written]
  exact FieldWrite.of_store _ _ _ valid

set_option maxRecDepth 17000 in
theorem mul_native (s : Arm64.State) (ops : Crypto.BlsFpMul.ARM64.Operands s)
    (valid : (fieldRegion (s.readReg64 .x0)).Valid) : Nonempty (NativeScalar .multiply s (runDecoded (leafCode .multiply) s)) := by
  obtain ⟨word, numeric, memory, pc, sp, live, outReg, inReg, _, _⟩ := Crypto.BlsFpMul.ARM64.serial s ops
  refine ⟨⟨word, memory, ?_, numeric, pc, sp, live, outReg, inReg⟩⟩
  change FieldWrite (Crypto.BlsFpMul.ARM64.frameMemory s) (runDecoded Crypto.BlsFpMul.ARM64.code s).mem (s.readReg64 .x0) word
  rw [memory]
  exact FieldWrite.of_store _ _ _ valid

theorem replay_leaf {base : Word} {s : Arm64.State} (op : Operation)
    (pc : s.pc = ((opImage op).program base).base)
    (loaded : ((opImage op).program base).CodeLoaded s.mem)
    (running : (runDecoded (leafCode op) s).status = .Running) :
    ∃ events, Replay ((opImage op).program base) s (leafCode op) events (runDecoded (leafCode op) s) ∧
      LinkedExecution base s events (runDecoded (leafCode op) s) := by
  have localCode := checkStraightLine_permitted (checked_leaf op)
  have raw := loaded
  rw [defines_leaf] at raw pc
  obtain ⟨events, run⟩ := fragment_replay (checked_leaf op) (by simpa using pc) raw running
  have linked : Replay ((opImage op).program base) s (leafCode op) events (runDecoded (leafCode op) s) := by
    rw [defines_leaf]
    exact run
  exact ⟨events, linked, replay_linked linked localCode⟩

end Crypto.BlsFp2Square.ARM64
