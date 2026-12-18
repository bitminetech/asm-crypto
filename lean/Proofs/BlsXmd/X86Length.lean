import Proofs.BlsXmd.X86Message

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

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

def highReg (x : Val) := Value.trunc .d ((Value.trunc .d x) >>> (8 : Nat))

theorem low32 (x : Val) : Value.trunc .d x = (x.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Value.trunc,show Size.mask .d = BitVec.ofNat 64 (2^32-1) by decide,
    BitVec.getLsbD_and,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
  simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,decide_eq_true hi,
    Bool.true_and,Bool.and_comm]

theorem highReg_byte (n : Nat) (le : n ≤ maxLength) :
    (highReg (BitVec.ofNat 64 n)).truncate 8 = (UInt8.ofNat (n/256)).toBitVec := by
  rw [highReg,low32,low32]
  exact ARM64.length_high_byte n le

def forLength (s : Cpu) : Cpu :=
  let x := Value.trunc .d (s.regs.get .r12)
  let y := x >>> (8 : Nat)
  let (cf,t) := s.undefBit
  let (ofl,u) := t.undefBit
  let (af,v) := u.undefBit
  {s with regs := (s.regs.set .rax x).set .rax (highReg (s.regs.get .r12))
          rip := s.rip+6#64
          oracle := v.oracle
          flags := Flags.shiftFlags .shr .d x y 8 cf ofl af s.flags}

theorem move_d (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.mov .d (.reg .rax) (.reg .r12),3⟩ s =
      {s with regs := s.regs.set .rax (Value.trunc .d (s.regs.get .r12)),rip := s.rip+3#64} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Value.writeView,Value.trunc,BitVec.and_assoc]

theorem shift_d (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.shift .shr .d (.reg .rax) (.imm8 8#8),3⟩ s =
      let x := Value.trunc .d (s.regs.get .rax)
      let y := Value.trunc .d x >>> (8 : Nat)
      let (cf,t) := s.undefBit
      let (ofl,u) := t.undefBit
      let (af,v) := u.undefBit
      {s with regs := s.regs.set .rax (Value.trunc .d y)
              rip := s.rip+3#64
              oracle := v.oracle
              flags := Flags.shiftFlags .shr .d x y 8 cf ofl af s.flags} := by
  simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Flags.shiftCount,Value.writeView,Cpu.undefBit]

theorem mov_shr (live : s.ms = none) :
    X86.run (putLength.take 2) s = forLength s ∧
    rangeEvents (putLength.take 2) s = record s.rip (putLength.take 2) [[],[]] := by
  simp (disch := exact live) only [putLength,List.take,X86.run,List.foldl_cons,List.foldl_nil,
    rangeEvents,record,move_d,shift_d]
  simp [forLength,highReg,Cpu.undefBit,BitVec.add_assoc,Value.trunc,BitVec.and_assoc,
    localAccesses,dataAccesses,operandAccess]

theorem store_zero (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.mov .b (.mem {base := some .rdi,disp := 2#64}) (.imm 0#64),4⟩ s =
      {s with mem := s.mem.write (s.regs.get .rdi + 2#64) 0#8,rip := s.rip + 4#64} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Ea.addr,Ea.offset,Cpu.writeMem,Cpu.setRip,Mem.writeSize,Mem.writeN,Size.bytes,Value.trunc,Size.mask]

def lengthRows (dest : Val) : Rows := [[wb dest],[wb (dest+1#64)],[wb (dest+2#64)],[]]

def putBytes (s : Cpu) : Cpu :=
  let dst := s.regs.get .rdi
  let mem := (s.mem.write dst ((s.regs.get .rax).truncate 8)).write (dst+1#64) ((s.regs.get .r12).truncate 8)
  {s with regs := s.regs.set .rdi (dst+3#64)
          mem := mem.write (dst+2#64) 0#8
          flags := Flags.add .q dst 3#64 s.flags
          rip := s.rip+14#64}

theorem bytes_run (live : s.ms = none) :
    X86.run (putLength.drop 2) s = putBytes s ∧
    rangeEvents (putLength.drop 2) s =
      record s.rip (putLength.drop 2) (lengthRows (s.regs.get .rdi)) := by
  simp (disch := exact live) only [putLength,List.drop,X86.run,List.foldl_cons,List.foldl_nil,
    rangeEvents,record,lengthRows,store_byte,store_zero,addRI]
  simp [putBytes,BitVec.add_assoc,wb,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

#print axioms low32
#print axioms highReg_byte
#print axioms move_d
#print axioms shift_d
#print axioms mov_shr
#print axioms store_zero
#print axioms bytes_run

end Crypto.BlsXmd.X86_64
