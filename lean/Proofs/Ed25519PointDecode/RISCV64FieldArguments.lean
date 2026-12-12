import Proofs.Ed25519PointDecode.RISCV64Segments

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.RISCV64.SailPort (ChunkPacked validPoly)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace NativeOp decodeNative observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op scalar decodeChunk execute checkFragment dataEvents)
open Crypto.Keccak256 (byteLength)

inductive FieldOperation where
  | mul | add | sub | pow | freeze
  deriving DecidableEq

def FieldOperation.offset : FieldOperation → Nat
  | .mul => mulOffset
  | .add => addOffset
  | .sub => subOffset
  | .pow => powOffset
  | .freeze => freezeOffset

inductive Argument where
  | stack (offset : Nat)
  | literal (offset : Nat)
  | regOffset (source : Reg) (offset : Nat)
  deriving DecidableEq

def Argument.address (base : Addr) (s : CPU) : Argument → Addr
  | .stack n => s.reg 2#5 + BitVec.ofNat 64 n
  | .literal n => base + BitVec.ofNat 64 n
  | .regOffset source n => s.reg source + BitVec.ofNat 64 n

def Argument.code (dst : Reg) (pc : Nat) : Argument → List Op
  | .stack 0 => [scalar (.add dst 0 2) 2]
  | .stack (n + 1) => [scalar (.addi dst 2 (BitVec.ofNat 64 (n + 1))) 2]
  | .literal n => [scalar (.auipc dst 0) 4,
      scalar (.addi dst dst (BitVec.ofNat 64 n - BitVec.ofNat 64 pc)) 4]
  | .regOffset source 0 => [scalar (.add dst 0 source) 2]
  | .regOffset source (n + 1) => [scalar (.addi dst source (BitVec.ofNat 64 (n + 1))) 4]

structure FieldStage where
  first : Nat
  startPC : Nat
  callPC : Nat
  call : FieldOperation
  args : List (Reg × Argument)

def FieldStage.code (s : FieldStage) : List Op :=
  let args := (s.args.foldl (fun (code, pc) (reg, arg) =>
    let next := arg.code reg pc
    (code ++ next, pc + (next.map Op.width).sum)) ([], s.startPC)).1
  args ++ [.core (.core (.jal 1#5 (BitVec.ofNat 64 s.call.offset - BitVec.ofNat 64 s.callPC)))]

def stackArguments (a b out : Nat) : List (Reg × Argument) :=
  [(10, .stack a), (11, .stack b), (12, .stack out)]

def freezeArguments (a out : Nat) : List (Reg × Argument) :=
  [(10, .stack a), (11, .stack out)]

def candidateStages : Array FieldStage := #[
  ⟨42, 106, 112, .mul, stackArguments 0 0 32⟩,
  ⟨46, 116, 128, .mul, [(12, .stack 96), (10, .stack 32), (11, .literal coefficientOffset)]⟩,
  ⟨51, 132, 138, .add, stackArguments 96 320 64⟩,
  ⟨55, 142, 148, .sub, stackArguments 32 320 96⟩,
  ⟨59, 152, 158, .mul, stackArguments 64 64 32⟩,
  ⟨63, 162, 168, .mul, stackArguments 32 64 128⟩,
  ⟨67, 172, 178, .mul, stackArguments 128 128 32⟩,
  ⟨71, 182, 188, .mul, stackArguments 32 64 256⟩,
  ⟨75, 192, 198, .mul, stackArguments 96 256 192⟩,
  ⟨79, 202, 214, .pow, [(10, .stack 192), (11, .literal exponentOffset), (12, .stack 256)]⟩,
  ⟨84, 218, 224, .mul, stackArguments 96 128 160⟩,
  ⟨88, 228, 234, .mul, stackArguments 160 256 32⟩,
  ⟨92, 238, 244, .mul, stackArguments 32 32 224⟩,
  ⟨96, 248, 254, .mul, stackArguments 224 64 256⟩,
  ⟨100, 258, 262, .freeze, freezeArguments 256 224⟩,
  ⟨103, 266, 270, .freeze, freezeArguments 96 128⟩,
  ⟨106, 274, 280, .sub, stackArguments 288 128 256⟩,
  ⟨110, 284, 288, .freeze, freezeArguments 256 192⟩,
  ⟨146, 392, 404, .mul, [(12, .stack 160), (10, .stack 32), (11, .literal sqrtMinusOneOffset)]⟩,
  ⟨152, 412, 416, .freeze, [(10, .regOffset 18 0), (11, .stack 96)]⟩,
  ⟨167, 456, 462, .sub, stackArguments 288 96 160⟩,
  ⟨171, 466, 470, .freeze, freezeArguments 160 96⟩,
  ⟨195, 540, 548, .mul, [(12, .regOffset 8 96), (10, .stack 96), (11, .stack 0)]⟩]

def stageAt (i : Fin candidateStages.size) : FieldStage := candidateStages[i]

def stageCode (i : Fin candidateStages.size) : List Op := (stageAt i).code

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem candidateStages_decoded :
    ∀ i : Fin candidateStages.size,
      byteLength (prefixImage (stageAt i).first) = (stageAt i).startPC ∧
      (image (stageAt i).first (stageCode i).length).mapM decodeChunk = some (stageCode i) := by
  decide +kernel

structure FieldCallEntry (base : Addr) (stage : FieldStage) (before entered : CPU) : Prop where
  arguments : stage.args.map (fun arg => entered.reg arg.1) =
    stage.args.map (fun arg => arg.2.address base before)
  pc : entered.pc = base + BitVec.ofNat 64 stage.call.offset
  link : entered.reg 1#5 = base + BitVec.ofNat 64 (stage.callPC + 4)
  stack : entered.reg 2#5 = before.reg 2#5
  output : entered.reg 8#5 = before.reg 8#5
  sign : entered.reg 9#5 = before.reg 9#5
  memory : entered.mem = before.mem

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem stage_argument_effect (base : Addr) (i : Fin candidateStages.size) (s : CPU)
    (atStage : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    FieldCallEntry base (stageAt i) s (execute (stageCode i) s) := by
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [stageCode, FieldStage.code, stageAt, candidateStages,
      stackArguments, freezeArguments, Argument.code, Argument.address, FieldOperation.offset,
      mulOffset, addOffset, subOffset, powOffset, freezeOffset, coefficientOffset, exponentOffset, sqrtMinusOneOffset,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.reg, CPU.advance, CPU.put, Op.width,
      Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.width, BitVec.add_assoc] at atStage ⊢
  all_goals rw [atStage] <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem stage_certificates :
    ∀ i : Fin candidateStages.size,
      let region := image (stageAt i).first (stageCode i).length
      byteLength (prefixImage (stageAt i).first) + byteLength region + 2 ≤ 590 ∧
      (∀ parcel ∈ region, ChunkPacked parcel) ∧
      checkFragment region 0 (stageCode i) = true ∧
      (∀ parcel ∈ region, (decodeChunk parcel).map
        (fun op => NativeOp.core (.core (.core op))) = decodeNative parcel) ∧
      (region.all (fun parcel => (decodeChunk parcel).any validPoly)) = true := by
  unfold ChunkPacked
  decide +kernel

theorem stageSailPath {base : Addr} {scope : BorrowScope} {s : CPU} (i : Fin candidateStages.size)
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (even : s.pc.toNat % 2 = 0) (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode (stageCode i) s) (execute (stageCode i) s) := by
  obtain ⟨extent, packed, checked, agrees, valid⟩ := stage_certificates i
  refine segment (start := (stageAt i).first) (count := (stageCode i).length) (stageCode i) text
    (by rw [(candidateStages_decoded i).1]; exact pc) even extent packed checked agrees valid rights ?_
  have empty : dataEvents (stageCode i) s = [] := by fin_cases i <;> rfl
  intro _ member
  rw [empty] at member
  exact False.elim (List.not_mem_nil member)

end Crypto.Ed25519.PointDecode.RISCV64
