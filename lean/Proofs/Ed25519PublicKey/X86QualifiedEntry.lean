import Models.Ed25519PublicKeyEntryImage
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86
open Crypto.Poly1305.X86_64 (callerEnter step_mov)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

def entryImage := EntryImage.X86_64.instructions

def save := callerEnter 200#64 7

def nop : Instr := ⟨.nop (some (.mem {base := some .rax})), 3⟩

def decode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x0f, 0x1f, 0x00] then some nop else seedDecode bytes

def expandSetup : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, nop,
    ⟨.lea .q .rsi {base := some .rsp}, 4⟩]

def mulSetup : List Instr :=
  [⟨.lea .q .rdi {base := some .rsp}, 4⟩,
    ⟨.lea .q .rsi {ripRel := true, disp := 0x1c8d#64}, 7⟩,
    ⟨.lea .q .rdx {base := some .rsp, disp := 64#64}, 5⟩]

def encodeSetup : List Instr :=
  [⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩, ⟨.lea .q .rdi {base := some .rsp, disp := 64#64}, 5⟩]

def restore := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 200#64 7

set_option maxRecDepth 8192 in
theorem entry_decodes :
    (entryImage.take 7).mapM decode = some save ∧
    ((entryImage.drop 7).take 3).mapM decode = some expandSetup ∧
    decodeAt decode entryImage 27 = some (seedCall (1040#64 - 32#64)) ∧
    ((entryImage.drop 11).take 3).mapM decode = some mulSetup ∧
    decodeAt decode entryImage 48 = some (seedCall (2640#64 - 53#64)) ∧
    ((entryImage.drop 15).take 2).mapM decode = some encodeSetup ∧
    decodeAt decode entryImage 61 = some (seedCall (4688#64 - 66#64)) ∧
    (entryImage.drop 18).mapM decode = some restore := by decide +kernel


theorem expandArguments (s : Cpu) (live : s.ms = none) :
    let out := execute expandSetup s
    out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsi = s.regs.get .rsp ∧
      out.regs.get .rbx = s.regs.get .rsi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem := by
  have noop (u : Cpu) (running : u.ms = none) : step nop u = {u with rip := u.rip + 3#64} :=
    step_nop _ running rfl
  simp (config := {decide := true}) [execute, expandSetup, step_mov, step_lea, live, noop,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

theorem multiplyArguments (s : Cpu) (live : s.ms = none) :
    let out := execute mulSetup s
    out.regs.get .rdi = s.regs.get .rsp ∧ out.regs.get .rsi = s.rip + 7320#64 ∧
      out.regs.get .rdx = s.regs.get .rsp + 64#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem := by
  simp only [mulSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  simp (config := {decide := true}) [Value.writeView_q, Ea.offset, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc]

theorem encodeArguments (s : Cpu) (live : s.ms = none) :
    let out := execute encodeSetup s
    out.regs.get .rdi = s.regs.get .rsp + 64#64 ∧ out.regs.get .rsi = s.regs.get .rbx ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [execute, encodeSetup, step_mov, step_lea, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same]

end Crypto.Ed25519.PublicKey.X86_64.Qualified
