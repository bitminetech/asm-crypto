import Proofs.BlsXmd.X86Transfer

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

variable {p : Plan c} {q : Plan d} {i k n : Nat}

theorem readQ (s : Cpu) (dst base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.mov .q (.reg dst) (.mem {base := some base, disp := displacement}),len⟩ s =
      {s with regs := s.regs.set dst ((s.mem.readSize .q (s.regs.get base + displacement))),
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Ea.addr,Ea.offset,Cpu.readMem]

theorem addRR (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .add .q (.reg dst) (.reg src),len⟩ s =
      {s with regs := s.regs.set dst ((s.regs.get dst) + (s.regs.get src)),
              flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.addResult,Cpu.getReg,Cpu.setReg,Value.writeView_q,
    Value.trunc_q]

theorem addRM (s : Cpu) (dst base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .add .q (.reg dst) (.mem {base := some base, disp := displacement}),len⟩ s =
      {s with regs := s.regs.set dst ((s.regs.get dst) + (s.mem.readSize .q (s.regs.get base + displacement))),
              flags := Flags.add .q (s.regs.get dst) (s.mem.readSize .q (s.regs.get base + displacement)) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.addResult,Cpu.getReg,Cpu.setReg,Value.writeView_q,
    Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]

theorem addRI (s : Cpu) (dst : GPR) (imm : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .add .q (.reg dst) (.imm imm),len⟩ s =
      {s with regs := s.regs.set dst ((s.regs.get dst) + imm),
              flags := Flags.add .q (s.regs.get dst) imm s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.addResult,Cpu.getReg,Cpu.setReg,Value.writeView_q,
    Value.trunc_q]

theorem addMR (s : Cpu) (src base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .add .q (.mem {base := some base, disp := displacement}) (.reg src),len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get base + displacement) ((s.mem.readSize .q (s.regs.get base + displacement)) + (s.regs.get src)),
              flags := Flags.add .q (s.mem.readSize .q (s.regs.get base + displacement)) (s.regs.get src) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.addResult,Cpu.getReg,Ea.addr,Ea.offset,
    Cpu.writeMem,Cpu.readMem,Value.trunc_q]

theorem addMI (s : Cpu) (base : GPR) (displacement imm : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .add .q (.mem {base := some base, disp := displacement}) (.imm imm),len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get base + displacement) ((s.mem.readSize .q (s.regs.get base + displacement)) + imm),
              flags := Flags.add .q (s.mem.readSize .q (s.regs.get base + displacement)) imm s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.addResult,Ea.addr,Ea.offset,Cpu.writeMem,
    Cpu.readMem,Value.trunc_q]

theorem subRR (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .sub .q (.reg dst) (.reg src),len⟩ s =
      {s with regs := s.regs.set dst ((s.regs.get dst) - (s.regs.get src)),
              flags := Flags.sub .q (s.regs.get dst) (s.regs.get src) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.subResult,Cpu.getReg,Cpu.setReg,Value.writeView_q,
    Value.trunc_q]

theorem subRM (s : Cpu) (dst base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .sub .q (.reg dst) (.mem {base := some base, disp := displacement}),len⟩ s =
      {s with regs := s.regs.set dst ((s.regs.get dst) - (s.mem.readSize .q (s.regs.get base + displacement))),
              flags := Flags.sub .q (s.regs.get dst) (s.mem.readSize .q (s.regs.get base + displacement)) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Flags.subResult,Cpu.getReg,Cpu.setReg,Value.writeView_q,
    Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]

theorem cmpRI (s : Cpu) (dst : GPR) (imm : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg dst) (.imm imm),len⟩ s =
      {s with flags := Flags.sub .q (s.regs.get dst) imm s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.getReg,Value.trunc_q]

theorem cmpMR (s : Cpu) (src base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem {base := some base, disp := displacement}) (.reg src),len⟩ s =
      {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get base + displacement)) (s.regs.get src) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.getReg,Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]

theorem cmpRR (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg dst) (.reg src),len⟩ s =
      {s with flags := Flags.sub .q (s.regs.get dst) (s.regs.get src) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.getReg,Value.trunc_q]

theorem xorRM (s : Cpu) (dst base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .xor .q (.reg dst) (.mem {base := some base, disp := displacement}),len⟩ s =
      {s with regs := s.regs.set dst ((s.regs.get dst) ^^^ (s.mem.readSize .q (s.regs.get base + displacement))),
              flags := Flags.logic .q ((s.regs.get dst) ^^^ (s.mem.readSize .q (s.regs.get base + displacement))) s.undefBit.1 s.flags,
              oracle := s.undefBit.2.oracle,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.writeOperand,Cpu.undefBit,Cpu.getReg,Cpu.setReg,Value.writeView_q,
    Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]


theorem select_run (s : Cpu) (live : s.ms = none) :
    X86.step selectCount s =
      {s with regs := s.regs.set .rcx (if Cc.a.eval s.flags then s.regs.get .rax else s.regs.get .rcx)
              rip := s.rip + 4#64} := by
  simp [selectCount,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
    Value.trunc_q,Value.writeView_q]

theorem branch (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (valid : canonical (s.rip + 2#64 + disp) = true) :
    X86.step ⟨.jcc cc disp,2⟩ s =
      {s with rip := if cc.eval s.flags then s.rip + 2#64 + disp else s.rip + 2#64} := by
  cases h : cc.eval s.flags <;> simp [X86.step,Cpu.stopped,live,Cpu.setRipChecked,Cpu.setRip,h,valid]

theorem jump_run (s : Cpu) (disp : Val) (len : Nat) (live : s.ms = none)
    (valid : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp),len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len + disp} := by
  simp [X86.step,Cpu.stopped,live,Cpu.setRipChecked,valid]

#print axioms readQ
#print axioms addRR
#print axioms addRM
#print axioms addRI
#print axioms addMR
#print axioms addMI
#print axioms subRR
#print axioms subRM
#print axioms cmpRI
#print axioms cmpMR
#print axioms cmpRR
#print axioms xorRM
#print axioms select_run
#print axioms branch
#print axioms jump_run

end Crypto.BlsXmd.X86_64
