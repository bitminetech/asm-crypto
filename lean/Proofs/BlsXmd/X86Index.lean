import Proofs.BlsXmd.X86Operations
import Proofs.BlsXmd.X86Frame
import Proofs.BlsXmd.ARMFields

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

open Crypto.BlsXmd.ARM64 (append_byte trunc_nat)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

theorem store_byte (s : Cpu) (base src : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.mov .b (.mem {base := some base, disp := off}) (.reg src),len⟩ s =
      {s with mem := s.mem.write (s.regs.get base + off) ((s.regs.get src).truncate 8)
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,
    Ea.addr,Ea.offset,Cpu.writeMem,Cpu.setRip,Mem.writeSize,Mem.writeN,Size.bytes,Value.trunc,Size.mask]
  exact congrArg (s.mem.write _) (BitVec.and_allOnes (x := (s.regs.get src).setWidth 8))

def indexed (s : Cpu) : Cpu :=
  let dst := s.regs.get .r13 + 392#64
  let index := s.mem.readSize .q (s.regs.get .rsp)
  {s with regs := ((s.regs.set .rdi dst).set .rax index).set .rdi (dst+1#64)
          flags := Flags.add .q dst 1#64 s.flags
          mem := s.mem.write dst (index.truncate 8)
          rip := s.rip + 17#64}

def indexRows (sp dst : Val) : Rows := [[],[rd sp],[wb dst],[]]

theorem index_run (live : s.ms = none) : X86.run putIndex s = indexed s := by
  simp (disch := exact live) only [putIndex,X86.run,List.foldl_cons,List.foldl_nil,lea_q,readQ,store_byte,addRI]
  simp (config := {decide := true}) [indexed,Regs.get_set_ne,BitVec.add_assoc]

theorem index_events (live : s.ms = none) :
    rangeEvents putIndex s = record s.rip putIndex (indexRows (s.regs.get .rsp) (s.regs.get .r13+392#64)) := by
  simp (disch := exact live) only [putIndex,rangeEvents,record,indexRows,lea_q,readQ,store_byte]
  simp (config := {decide := true}) [rd,wb,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

def Plan.front (p : Plan c) (i : Nat) := previous p.seed p.suffix i ++ i2osp (i+1) 1

theorem Plan.front_size (p : Plan c) (i : Nat) : (p.front i).size = 33 := by
  rw [Plan.front,ByteArray.size_append,previous_size p.seed_size,counter_encoding]
  rfl

def Plan.indexStart (p : Plan c) :=
  record (addr c.base 402) putIndex (indexRows p.sp (addr p.work.base 400))

theorem RoundStart.index (h : RoundStart p s i) (ready : Loaded c s) :
    Path c s p.indexStart (indexed s) ∧ Frame p s (indexed s) ∧ Progress p (indexed s) i ∧
    (indexed s).rip = addr c.base 419 ∧ (indexed s).regs.get .rdi = addr p.work.base 401 ∧
    Holds (byteView (indexed s).mem) p.data (p.front i) := by
  have cap := p.bound
  have g := h.stable
  have ptr : s.regs.get .r13 + 392#64 = addr p.work.base 400 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have r : Granted c.auth (rd p.sp) := by
    simpa [addr] using p.slotRead (i := 0) (by decide)
  have w := p.window.writeByte (n := 400) (by omega)
  have path := ready.worker.recorded (checked_putIndex_402 c.image) h.pc
    (by rw [index_run h.live]; exact h.live) (index_events h.live)
    (by simp [indexRows,g.stack,ptr,r,w])
  rw [index_run h.live,h.pc,g.stack,ptr] at path
  have mem : byteView (indexed s).mem =
      (byteView s.mem).write8 (addr p.work.base 400) (UInt8.ofNat (i+1)).toBitVec := by
    have counter := h.counters.counter
    simp [slotWord,addr] at counter
    simp only [indexed,g.stack,counter,ptr,trunc_nat,byteView_write]
  have store : Writes (byteView s.mem) (byteView (indexed s).mem) (addr p.work.base 400) 1 := by
    rw [mem];exact Writes.byte _ _ _
  have fits : 400+1 ≤ p.work.bytes := by omega
  refine ⟨path,Frame.work store fits,⟨⟨?_,?_,?_,?_,path.df.trans g.direction⟩,?_,h.live,
    h.material.store store fits (by decide),h.output.store store fits,h.active,h.counters.store store fits⟩,
    ?_,?_,?_⟩
  · simp (config := {decide := true}) [indexed,Regs.get_set_ne,g.stack]
  · simp (config := {decide := true}) [indexed,Regs.get_set_ne,g.len]
  · simp (config := {decide := true}) [indexed,Regs.get_set_ne,g.work]
  · simp (config := {decide := true}) [indexed,Regs.get_set_ne,g.output]
  · simpa (config := {decide := true}) [Tagged,indexed,Regs.get_set_ne] using h.tag
  · change s.rip+17#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  · simp [indexed,addr,BitVec.add_assoc,g.work,Plan.buf]
  · have size := previous_size p.seed_size p.suffix i
    have eq : addr p.data (Crypto.BlsXmd.previous p.seed p.suffix i).size = addr p.work.base 400 := by
      rw [size,Plan.data,addr_add]
    rw [mem,← eq,Plan.front,counter_encoding]
    exact append_byte h.previous (by omega) _

#print axioms store_byte
#print axioms index_run
#print axioms index_events
#print axioms Plan.front_size
#print axioms RoundStart.index

end Crypto.BlsXmd.X86_64
