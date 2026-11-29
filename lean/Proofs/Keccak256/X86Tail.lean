import Proofs.Keccak256.X86Entry
import Proofs.Keccak256.RISCV64Padding
import Proofs.Keccak256.LaneBytes

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_write byteView_write64)
open Crypto.HMACSHA256.X86_64 (storeWord storeSteps copyByte copySteps copy_done q_trunc)
open Crypto.HKDFSHA256.X86_64 (store_imm)
open Crypto.Keccak256.RISCV64 (paddingBytes)

def bufferAddress : Ea := { base := some .rsp, disp := 200#64 }
def remainderAddress : Ea := { base := some .rsp, disp := 408#64 }

def tailZeroSetup : List Instr :=
  [⟨.lea .q .rdi bufferAddress, 8⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .d (.reg .rcx) (.imm 17#64), 5⟩]

def tailCopySetup : List Instr :=
  [⟨.lea .q .rdi bufferAddress, 8⟩, ⟨.mov .q (.reg .rcx) (.mem remainderAddress), 8⟩]

def firstMarker : Ea := { base := some .rsi, index := some .rcx, scale := .s1 }
def lastMarker : Ea := { base := some .rsi, disp := 135#64 }

def suffixMarkers : List Instr :=
  [⟨.bin .xor .b (.mem firstMarker) (.imm 1#64), 4⟩,
   ⟨.bin .xor .b (.mem lastMarker) (.imm 0xffffffffffffff80#64), 7⟩]

def suffixCode : List Instr :=
  [⟨.lea .q .rsi bufferAddress, 8⟩, ⟨.mov .q (.reg .rcx) (.mem remainderAddress), 8⟩] ++ suffixMarkers ++
  [⟨.mov .q (.mem remainderAddress) (.imm 136#64), 12⟩,
   ⟨.mov .q (.mem { base := some .rsp, disp := 416#64 }) (.imm 1#64), 12⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 19000000 in
theorem tail_decoded :
    [102, 110, 112, 117, 120, 128, 136, 138, 146, 154, 158, 165, 177].map decodeAt =
      (tailZeroSetup ++ [storeWord] ++ tailCopySetup ++ [copyByte] ++ suffixCode).map some := by
  decide +kernel

theorem lea_buffer (cpu : Cpu) (r : GPR) (live : cpu.ms = none) :
    X86.step ⟨.lea .q r bufferAddress, 8⟩ cpu =
      { cpu with
        regs := cpu.regs.set r (cpu.regs.get .rsp + 200#64)
        rip := cpu.rip + 8#64 } := by
  simp [X86.step, Cpu.stopped, live, bufferAddress, Ea.addr, Ea.offset, Cpu.setReg,
    Cpu.setRip, Value.writeView]

set_option maxRecDepth 8192 in
theorem tail_zero_ready (cpu : Cpu) (live : cpu.ms = none) :
    let out := runRoundCode tailZeroSetup cpu
    out.rip = cpu.rip + 15#64 ∧ out.ms = none ∧ out.flags.df = cpu.flags.df ∧ out.mem = cpu.mem ∧
      out.regs.get .rsp = cpu.regs.get .rsp ∧ out.regs.get .rsi = cpu.regs.get .rsi ∧
      out.regs.get .rdi = cpu.regs.get .rsp + 200#64 ∧ out.regs.get .rcx = 17#64 ∧ out.regs.get .rax = 0#64 := by
  simp (config := { decide := true }) [runRoundCode, tailZeroSetup, lea_buffer, zero_r32,
    X86.step_mov_reg_imm, live, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Regs.get_set_ne, Flags.logic, Flags.fromResult, BitVec.add_assoc]

theorem tail_copy_ready (cpu : Cpu) (live : cpu.ms = none) :
    runRoundCode tailCopySetup cpu =
      { cpu with
        regs := (cpu.regs.set .rdi (cpu.regs.get .rsp + 200#64)).set .rcx
          (cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64))
        rip := cpu.rip + 16#64 } := by
  simp (config := { decide := true }) [runRoundCode, tailCopySetup, lea_buffer, remainderAddress,
    load_reg, live, Regs.get_set_ne, BitVec.add_assoc]

private theorem byte_read (mem : Mem) (address : Val) :
    mem.readSize .b address = (mem.read address).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

private theorem byte_write (mem : Mem) (address value : Val) :
    mem.writeSize .b address value = mem.write address (value.setWidth 8) := by
  simp [Mem.writeSize, Mem.writeN, Size.bytes]

theorem xor_byte (cpu : Cpu) (ea : Ea) (mask : Val) (n : Nat)
    (live : cpu.ms = none) (plain : ea.lock = false) (segment : ea.seg = none) :
    let address := ea.addr cpu (cpu.rip + BitVec.ofNat 64 n)
    let mixed := Value.trunc .b (cpu.mem.readSize .b address ^^^ Value.trunc .b mask)
    X86.step ⟨.bin .xor .b (.mem ea) (.imm mask), n⟩ cpu =
      { cpu.undefBit.2 with
        mem := cpu.mem.write address (cpu.mem.read address ^^^ mask.setWidth 8)
        flags := Flags.logic .b mixed cpu.undefBit.1 cpu.flags
        rip := cpu.rip + BitVec.ofNat 64 n } := by
  have view (v : Val) : (Value.trunc .b v).setWidth 8 = v.setWidth 8 := by
    simp only [Value.trunc, Size.mask, BitVec.setWidth_and]
    change v.setWidth 8 &&& BitVec.allOnes 8 = _
    exact BitVec.and_allOnes
  simp [X86.step, Cpu.stopped, live, plain, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Cpu.setRip, byte_write,
    BitVec.setWidth_xor, byte_read, view, Cpu.undefBit, Ea.addr, Ea.offset, segment]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem suffix_effect (cpu : Cpu) (remaining : Nat) (fits : remaining < 136) (live : cpu.ms = none)
    (count : cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64) = BitVec.ofNat 64 remaining) :
    let out := runRoundCode suffixCode cpu
    let stack := cpu.regs.get .rsp
    let buffer := stack + 200#64
    out.rip = cpu.rip + 51#64 ∧ out.ms = none ∧ out.flags.df = cpu.flags.df ∧
    out.regs.get .rsp = stack ∧ out.regs.get .rsi = buffer ∧
    byteView out.mem =
      ((paddingBytes (byteView cpu.mem) buffer remaining).write64 (stack + 408#64) 136#64).write64
        (stack + 416#64) 1#64 := by
  have readAfter (m : Mem) (p q : Val) (byte : BitVec 8) :
      (m.write p byte).read q = if q = p then byte else m.read q := by
    by_cases same : q = p
    · subst q
      simp only [if_true, Mem.read_write_same]
    · rw [if_neg same, Mem.read_write_ne _ _ _ _ same]
  simp (config := { decide := true }) [runRoundCode, suffixCode, suffixMarkers, lea_buffer,
    remainderAddress, load_reg, xor_byte, firstMarker, lastMarker, store_imm,
    live, Regs.get_set_ne, Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc, count,
    Cpu.undefBit, Flags.logic, Flags.fromResult, byteView_write64, byteView_write,
    byteView_read, paddingBytes, readAfter, BitVec.add_right_inj]

end Crypto.Keccak256.X86_64
