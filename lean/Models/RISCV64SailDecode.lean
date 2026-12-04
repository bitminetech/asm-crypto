import LeanRV64D.InstsEnd
import Models.RISCV64SHA256Decode

noncomputable section

namespace Crypto.RISCV64.SailPort

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1

/-- The image decoder runs in machine mode with compressed instructions enabled
and the landing-pad extension disabled by `mseccfg`. -/
def decodeState : SequentialState RegisterType trivialChoiceSource :=
  let s : SequentialState RegisterType trivialChoiceSource := default
  { s with regs := s.regs
    |>.insert .misa 0x800000000014112d
    |>.insert .cur_privilege .Machine
    |>.insert .mseccfg 0 }

def index : regidx → Reg
  | .Regidx r => r

/-- Project Sail scalar instructions onto the existing SHA-256 proof vocabulary. -/
def scalar : instruction → Option Op
  | .Make_instruction_R (.RTYPE (r, l, d, .ADD)) => some (.add (index d) (index l) (index r))
  | .Make_instruction_R (.RTYPE (r, l, d, .AND)) => some (.and (index d) (index l) (index r))
  | .Make_instruction_R (.RTYPE (r, l, d, .OR)) => some (.or (index d) (index l) (index r))
  | .Make_instruction_R (.RTYPE (r, l, d, .XOR)) => some (.xor (index d) (index l) (index r))
  | .Make_instruction_R (.RTYPEW (r, l, d, .ADDW)) => some (.addw (index d) (index l) (index r))
  | .Make_instruction_I (.ITYPE (imm, r, d, .ADDI)) => some (.addi (index d) (index r) (imm.signExtend 64))
  | .Make_instruction_I (.ITYPE (imm, r, d, .ANDI)) => some (.andi (index d) (index r) (imm.signExtend 64))
  | .Make_instruction_S (.SHIFTIOP (n, r, d, .SLLI)) => some (.slli (index d) (index r) n)
  | .Make_instruction_S (.SHIFTIOP (n, r, d, .SRLI)) => some (.srli (index d) (index r) n)
  | .Make_instruction_S (.SHIFTIWOP (n, r, d, .SLLIW)) => some (.slliw (index d) (index r) n)
  | .Make_instruction_S (.SHIFTIWOP (n, r, d, .SRLIW)) => some (.srliw (index d) (index r) n)
  | .Make_instruction_U (.UTYPE (imm, d, .AUIPC)) => some (.auipc (index d) ((imm ++ 0#12).signExtend 64))
  | .Make_instruction_L (.LOAD (off, r, d, true, 1)) => some (.load .byte (index d) (index r) (off.signExtend 64))
  | .Make_instruction_L (.LOAD (off, r, d, false, 4)) => some (.load .word (index d) (index r) (off.signExtend 64))
  | .Make_instruction_L (.LOAD (off, r, d, false, 8)) => some (.load .double (index d) (index r) (off.signExtend 64))
  | .Make_instruction_S (.STORE (off, r, b, 1)) => some (.store .byte (index r) (index b) (off.signExtend 64))
  | .Make_instruction_S (.STORE (off, r, b, 4)) => some (.store .word (index r) (index b) (off.signExtend 64))
  | .Make_instruction_S (.STORE (off, r, b, 8)) => some (.store .double (index r) (index b) (off.signExtend 64))
  | .Make_instruction_B (.BTYPE (off, r, l, t)) => do
    let t ← match t with
      | .BEQ => some Branch.eq
      | .BNE => some Branch.ne
      | .BLTU => some Branch.ltu
      | .BGEU => some Branch.geu
      | _ => none
    return .branch t (index l) (index r) (off.signExtend 64)
  | .Make_instruction_J (.JAL (imm, .Regidx 0#5)) => some (.jump (imm.signExtend 64))
  | .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)) => some .ret
  | _ => none

/-- Sail compressed execution returns the expanded scalar instruction. -/
def expanded : instruction → Option ExecutionResult
  | .Make_instruction_C (.C_ADDI4SPN (d, i)) => some (execute_C_ADDI4SPN d i)
  | .Make_instruction_C (.C_ADDI (i, d)) => some (execute_C_ADDI i d)
  | .Make_instruction_C (.C_LI (i, d)) => some (execute_C_LI i d)
  | .Make_instruction_C (.C_ADDI16SP i) => some (execute_C_ADDI16SP i)
  | .Make_instruction_C (.C_LUI (i, d)) => some (execute_C_LUI i d)
  | .Make_instruction_C (.C_ADDIW (i, d)) => some (execute_C_ADDIW i d)
  | .Make_instruction_C (.C_ANDI (i, d)) => some (execute_C_ANDI i d)
  | .Make_instruction_C (.C_AND (d, r)) => some (execute_C_AND d r)
  | .Make_instruction_C (.C_ADDW (d, r)) => some (execute_C_ADDW d r)
  | .Make_instruction_C (.C_LW (i, r, d)) => some (execute_C_LW i r d)
  | .Make_instruction_C (.C_SW (i, r, d)) => some (execute_C_SW i r d)
  | .Make_instruction_C (.C_LD (i, r, d)) => some (execute_C_LD i r d)
  | .Make_instruction_C (.C_SD (i, r, d)) => some (execute_C_SD i r d)
  | .Make_instruction_C (.C_LWSP (i, d)) => some (execute_C_LWSP i d)
  | .Make_instruction_C (.C_SWSP (i, r)) => some (execute_C_SWSP i r)
  | .Make_instruction_C (.C_SRLI (n, d)) => some (execute_C_SRLI n d)
  | .Make_instruction_C (.C_XOR (d, r)) => some (execute_C_XOR d r)
  | .Make_instruction_C (.C_OR (d, r)) => some (execute_C_OR d r)
  | .Make_instruction_C (.C_J i) => some (execute_C_J i)
  | .Make_instruction_C (.C_BEQZ (i, r)) => some (execute_C_BEQZ i r)
  | .Make_instruction_C (.C_BNEZ (i, r)) => some (execute_C_BNEZ i r)
  | .Make_instruction_C (.C_SLLI (n, d)) => some (execute_C_SLLI n d)
  | .Make_instruction_C (.C_LDSP (i, d)) => some (execute_C_LDSP i d)
  | .Make_instruction_C (.C_SDSP (i, r)) => some (execute_C_SDSP i r)
  | .Make_instruction_C (.C_JR r) => some (execute_C_JR r)
  | .Make_instruction_C (.C_MV (d, r)) => some (execute_C_MV d r)
  | .Make_instruction_C (.C_ADD (d, r)) => some (execute_C_ADD d r)
  | _ => none


abbrev DecodeResult :=
  EStateM.Result (Sail.Error exception) (SequentialState RegisterType trivialChoiceSource) instruction

/-- Decode a complete 16- or 32-bit instruction and retain Sail's resulting state. -/
def decodeResult (s : SequentialState RegisterType trivialChoiceSource)
    (read : Nat → BitVec 8) (off limit : Nat) : Option (Nat × DecodeResult) := do
  guard (off % 2 = 0 ∧ off + 2 ≤ limit)
  let low := read (off + 1) ++ read off
  if low.setWidth 2 = (3 : BitVec 2) then
    guard (off + 4 ≤ limit)
    return (4, (encdec_backwards (littleWord read off)).run s)
  else
    return (2, (encdec_compressed_backwards low).run s)

def decodeOn (s : SequentialState RegisterType trivialChoiceSource)
    (read : Nat → BitVec 8) (off limit : Nat) : Option (Nat × instruction) := do
    let (width, result) ← decodeResult s read off limit
    match result with
    | .ok inst _ => some (width, inst)
    | .error _ _ => none

def decode := decodeOn decodeState

theorem decodeResult_congr {s : SequentialState RegisterType trivialChoiceSource}
    {read other : Nat → BitVec 8} {off limit : Nat}
    (b0 : read off = other off)
    (b1 : read (off + 1) = other (off + 1))
    (b2 : read (off + 2) = other (off + 2))
    (b3 : read (off + 3) = other (off + 3)) :
    decodeResult s read off limit = decodeResult s other off limit := by
  simp only [decodeResult, littleWord, b0, b1, b2, b3]

/-- Interpret a decoded instruction in the existing SHA-256 proof vocabulary. -/
def scalarOp (inst : instruction) : Option Op :=
  match inst with
  | .Make_instruction_C (.C_NOP _) => some (.addi 0 0 0)
  | _ =>
    match expanded inst with
    | some (.ExecuteAs scalarInst) => scalar scalarInst
    | _ => scalar inst

def shaInstruction (decoded : Nat × instruction) : Option Instruction := do
  return ⟨← scalarOp decoded.2, decoded.1⟩

def decodeSHAImage (off : Nat) : Option Instruction :=
  (decode (fun i => image[i]!.toBitVec) off codeEnd).bind shaInstruction

/-- Enumerate the starts of a packed RV64GC instruction stream. The limit
separates instructions from literals and must fall on an instruction boundary. -/
def instructionStarts (read : Nat → BitVec 8) (limit off : Nat) :
    Nat → Option (List Nat)
  | 0 => if off = limit then some [] else none
  | fuel + 1 =>
    if off = limit then some [] else do
      let width := if (read off).setWidth 2 = (3 : BitVec 2) then 4 else 2
      guard (off + width ≤ limit)
      return off :: (← instructionStarts read limit (off + width) fuel)

def shaInstructionStarts : Option (List Nat) :=
  instructionStarts (fun i => image[i]!.toBitVec) codeEnd 0 (codeEnd / 2)

end Crypto.RISCV64.SailPort
