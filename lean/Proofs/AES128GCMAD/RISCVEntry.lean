import Proofs.AES128GCMAD.RISCVGuard
import Proofs.AES128GCMAD.RISCVResources
import Proofs.AES128GCMAE.RISCVEntryGrants

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk runDecoded DataGrants)
open Crypto.AES128GCMAE.RISCV64 (wrapperEnterCode wrapperLeaveCode wrapperStack wrapperSavedMemory wrapperEnter
  wrapper_enter_effect wrapperPC wrapper_pc_plus wrapperInputCount wrapperOutputCapacity WrapperHeaderRead)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def entryInstruction (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def readSealedArgs : List Op :=
  [entryInstruction (.add 9 0 10) 2, entryInstruction (.add 18 0 11) 2, entryInstruction (.add 19 0 12) 2,
    entryInstruction (.add 20 0 13) 2, entryInstruction (.add 21 0 14) 2, entryInstruction (.addi 10 0 3) 2,
    entryInstruction (.load .double 22 19 16) 4, entryInstruction (.addi 6 0 16) 2]

def readCapacityArgs : List Op :=
  [entryInstruction (.addi 10 0 1) 2, entryInstruction (.load .double 5 21 0) 4, entryInstruction (.addi 6 0 24) 2]

set_option maxRecDepth 10000 in
theorem frame_code_bound :
    checkFragment 0 (wrapperEnterCode.map Op.core ++ readSealedArgs) = true ∧
    checkFragment 0x4a [checkSealed] = true ∧ checkFragment 0x4e [subtractTag] = true ∧
    checkFragment 0x52 readCapacityArgs = true ∧ checkFragment 0x5a [checkCapacity] = true ∧
    checkFragment 0x5e [subtractHeader, checkCount] = true ∧
    checkFragment 0x278 (wrapperLeaveCode.map Op.core) = true := by
  decide +kernel

def readSealed (s : CPU) : CPU := runDecoded readSealedArgs (wrapperEnter s)

structure WrapperArguments (s out : CPU) : Prop where
  key : out.reg 9#5 = s.reg 10#5
  nonce : out.reg 18#5 = s.reg 11#5
  sealed : out.reg 19#5 = s.reg 12#5
  associated : out.reg 20#5 = s.reg 13#5
  output : out.reg 21#5 = s.reg 14#5

structure SealedHeader {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  pc : out.pc = wrapperPC base 0x4a
  arguments : WrapperArguments call.cpu out
  count : out.reg 22#5 = wrapperInputCount call.cpu
  tag : out.reg 6#5 = 16#64
  status : out.reg 10#5 = 3#64
  stack : out.reg 2#5 = wrapperStack call.cpu
  memory : out.mem = wrapperSavedMemory call.cpu

set_option maxRecDepth 8500 in
private theorem read_sealed_args (s : CPU) :
    runDecoded readSealedArgs s = ((((((((s.advance 18).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put
      19#5 (s.reg 12#5)).put 20#5 (s.reg 13#5)).put 21#5 (s.reg 14#5)).put 10#5 3#64).put
      22#5 (wrapperInputCount s)).put 6#5 16#64 := by
  simp (config := {decide := true}) [readSealedArgs, runDecoded, entryInstruction, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load, wrapperInputCount]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

attribute [local irreducible] runDecoded

set_option maxRecDepth 9000 in
theorem read_sealed_effect {base : Addr} (call : Invocation base) : SealedHeader call (readSealed call.cpu) := by
  let s := call.cpu
  let entered := wrapperEnter s
  have widths := wrapper_enter_effect s
  obtain ⟨regs, memory, pc⟩ := widths
  have initial (r : Reg) : entered.reg r = (s.put 2#5 (wrapperStack s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show entered.regs = _ from regs]
  have count : wrapperInputCount entered = wrapperInputCount s := by
    rw [wrapperInputCount, wrapperInputCount, initial, show entered.mem = _ from memory]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_false]
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ ((wrapper_header_read call).count j)
  have state := read_sealed_args entered
  change SealedHeader call (runDecoded readSealedArgs entered)
  rw [state]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, memory⟩
  all_goals simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, if_true, if_false, initial, count]
  rw [show entered.pc = _ from pc, call.pc, wrapper_pc_plus, wrapper_pc_plus]
  all_goals rfl

end Crypto.AES128GCMAD.RISCV64
