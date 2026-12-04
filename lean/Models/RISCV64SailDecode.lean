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
open instruction instruction_A instruction_B instruction_I instruction_J instruction_L
  instruction_R instruction_S instruction_U ExecutionResult iop sop bop rop ropw sopw uop in
def expanded : instruction → Option ExecutionResult
  | .Make_instruction_C (.C_ADDI4SPN (rdc, nzimm)) =>
    some ((let imm : (BitVec 12) := (0b00#2 +++ (nzimm +++ 0b00#2))
    let rd := (creg2reg_idx rdc)
    ((ExecuteAs (Make_instruction_I (ITYPE (imm, sp, rd, ADDI)))))))
  | .Make_instruction_C (.C_ADDI (imm, rsd)) =>
    some ((let imm : (BitVec 12) := (sign_extend (m := 12) imm)
    ((ExecuteAs (Make_instruction_I (ITYPE (imm, rsd, rsd, ADDI)))))))
  | .Make_instruction_C (.C_LI (imm, rd)) =>
    some ((let imm : (BitVec 12) := (sign_extend (m := 12) imm)
    ((ExecuteAs (Make_instruction_I (ITYPE (imm, zreg, rd, ADDI)))))))
  | .Make_instruction_C (.C_ADDI16SP imm) =>
    some ((let imm : (BitVec 12) := (sign_extend (m := 12) (imm +++ 0x0#4))
    ((ExecuteAs (Make_instruction_I (ITYPE (imm, sp, sp, ADDI)))))))
  | .Make_instruction_C (.C_LUI (imm, rd)) =>
    some ((let res : (BitVec 20) := (sign_extend (m := 20) imm)
    ((ExecuteAs (Make_instruction_U (UTYPE (res, rd, LUI)))))))
  | .Make_instruction_C (.C_ADDIW (imm, rsd)) =>
    some (((ExecuteAs (Make_instruction_A (ADDIW ((sign_extend (m := 12) imm), rsd, rsd))))))
  | .Make_instruction_C (.C_ANDI (imm, rsd)) =>
    some ((let rsd := (creg2reg_idx rsd)
    ((ExecuteAs (Make_instruction_I (ITYPE ((sign_extend (m := 12) imm), rsd, rsd, ANDI)))))))
  | .Make_instruction_C (.C_AND (rsd, rs2)) =>
    some ((let rsd := (creg2reg_idx rsd)
    let rs2 := (creg2reg_idx rs2)
    ((ExecuteAs (Make_instruction_R (RTYPE (rs2, rsd, rsd, AND)))))))
  | .Make_instruction_C (.C_ADDW (rsd, rs2)) =>
    some ((let rsd := (creg2reg_idx rsd)
    let rs2 := (creg2reg_idx rs2)
    ((ExecuteAs (Make_instruction_R (RTYPEW (rs2, rsd, rsd, ADDW)))))))
  | .Make_instruction_C (.C_LW (uimm, rsc, rdc)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b00#2))
    let rd := (creg2reg_idx rdc)
    let rs := (creg2reg_idx rsc)
    ((ExecuteAs (Make_instruction_L (LOAD (imm, rs, rd, false, 4)))))))
  | .Make_instruction_C (.C_SW (uimm, rsc1, rsc2)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b00#2))
    let rs1 := (creg2reg_idx rsc1)
    let rs2 := (creg2reg_idx rsc2)
    ((ExecuteAs (Make_instruction_S (STORE (imm, rs2, rs1, 4)))))))
  | .Make_instruction_C (.C_LD (uimm, rsc, rdc)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b000#3))
    let rd := (creg2reg_idx rdc)
    let rs := (creg2reg_idx rsc)
    ((ExecuteAs (Make_instruction_L (LOAD (imm, rs, rd, false, 8)))))))
  | .Make_instruction_C (.C_SD (uimm, rsc1, rsc2)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b000#3))
    let rs1 := (creg2reg_idx rsc1)
    let rs2 := (creg2reg_idx rsc2)
    ((ExecuteAs (Make_instruction_S (STORE (imm, rs2, rs1, 8)))))))
  | .Make_instruction_C (.C_LWSP (uimm, rd)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b00#2))
    ((ExecuteAs (Make_instruction_L (LOAD (imm, sp, rd, false, 4)))))))
  | .Make_instruction_C (.C_SWSP (uimm, rs2)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b00#2))
    ((ExecuteAs (Make_instruction_S (STORE (imm, rs2, sp, 4)))))))
  | .Make_instruction_C (.C_SRLI (shamt, rsd)) =>
    some ((let rsd := (creg2reg_idx rsd)
    ((ExecuteAs (Make_instruction_S (SHIFTIOP (shamt, rsd, rsd, SRLI)))))))
  | .Make_instruction_C (.C_XOR (rsd, rs2)) =>
    some ((let rsd := (creg2reg_idx rsd)
    let rs2 := (creg2reg_idx rs2)
    ((ExecuteAs (Make_instruction_R (RTYPE (rs2, rsd, rsd, XOR)))))))
  | .Make_instruction_C (.C_OR (rsd, rs2)) =>
    some ((let rsd := (creg2reg_idx rsd)
    let rs2 := (creg2reg_idx rs2)
    ((ExecuteAs (Make_instruction_R (RTYPE (rs2, rsd, rsd, OR)))))))
  | .Make_instruction_C (.C_J imm) =>
    some (((ExecuteAs (Make_instruction_J (JAL ((sign_extend (m := 21) (imm +++ 0#1)), zreg))))))
  | .Make_instruction_C (.C_BEQZ (imm, rs)) =>
    some (((ExecuteAs
        (Make_instruction_B
          (BTYPE ((sign_extend (m := 13) (imm +++ 0#1)), zreg, (creg2reg_idx rs), BEQ))))))
  | .Make_instruction_C (.C_BNEZ (imm, rs)) =>
    some (((ExecuteAs
        (Make_instruction_B
          (BTYPE ((sign_extend (m := 13) (imm +++ 0#1)), zreg, (creg2reg_idx rs), BNE))))))
  | .Make_instruction_C (.C_SLLI (shamt, rsd)) =>
    some (((ExecuteAs (Make_instruction_S (SHIFTIOP (shamt, rsd, rsd, SLLI))))))
  | .Make_instruction_C (.C_LDSP (uimm, rd)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b000#3))
    ((ExecuteAs (Make_instruction_L (LOAD (imm, sp, rd, false, 8)))))))
  | .Make_instruction_C (.C_SDSP (uimm, rs2)) =>
    some ((let imm : (BitVec 12) := (zero_extend (m := 12) (uimm +++ 0b000#3))
    ((ExecuteAs (Make_instruction_S (STORE (imm, rs2, sp, 8)))))))
  | .Make_instruction_C (.C_JR rs1) =>
    some (((ExecuteAs (Make_instruction_J (JALR ((zeros (n := 12)), rs1, zreg))))))
  | .Make_instruction_C (.C_MV (rd, rs2)) =>
    some (((ExecuteAs (Make_instruction_R (RTYPE (rs2, zreg, rd, ADD))))))
  | .Make_instruction_C (.C_ADD (rsd, rs2)) =>
    some (((ExecuteAs (Make_instruction_R (RTYPE (rs2, rsd, rsd, ADD))))))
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
