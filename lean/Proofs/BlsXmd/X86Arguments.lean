import Proofs.BlsXmd.X86Body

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

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word)

def captured (s : Cpu) : Cpu :=
  let n := s.mem.readSize .q (s.regs.get .rdx)
  {s with regs := (((s.regs.set .rbx (s.regs.get .rdi)).set .r12 n).set
            .r13 (s.regs.get .rcx+8#64)).set .r14 (s.regs.get .r8+24#64)
          rip := s.rip+14#64}

def headerState (s : Cpu) : Cpu :=
  let out := s.regs.get .r8
  {s with mem := (s.mem.writeSize .q (out+8#64) 24#64).writeSize .q (out+16#64) (s.regs.get .r12)
          rip := s.rip+12#64}

def captureRows (len : Val) : Rows := [[],[rd len],[],[]]
def outputRows (out : Val) : Rows := [[wr (out+8#64)],[wr (out+16#64)]]

theorem capture_run (live : s.ms = none) : X86.run capture s = captured s ∧
    rangeEvents capture s = record s.rip capture (captureRows (s.regs.get .rdx)) := by
  simp (disch := exact live) only [capture,X86.run,List.foldl_cons,List.foldl_nil,record,
    rangeEvents,captureRows,move_q,readQ,lea_q]
  simp (config := {decide := true}) [captured,Regs.get_set_ne,BitVec.add_assoc,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,rd]

theorem initOutput_run (live : s.ms = none) : X86.run initOutput s = headerState s ∧
    rangeEvents initOutput s = record s.rip initOutput (outputRows (s.regs.get .r8)) := by
  simp (disch := exact live) only [initOutput,X86.run,List.foldl_cons,List.foldl_nil,record,
    rangeEvents,outputRows,store_imm_q,store_reg_q]
  simp [headerState,BitVec.add_assoc,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,wr]

structure Arguments (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst) (s : Cpu) : Prop where
  pc : s.rip = addr c.base 14
  sp : s.regs.get .rsp = p.sp
  live : s.ms = none
  direction : s.flags.df = false
  msgReg : s.regs.get .rdi = msg.region.base
  dstReg : s.regs.get .rsi = dst.region.base
  workReg : s.regs.get .rcx = p.work.base
  outReg : s.regs.get .r8 = p.uniform.base
  message : msg.Encoded s
  tag : dst.Encoded s
  lengthRead : Granted c.auth (rd (s.regs.get .rdx))
  length : s.mem.readSize .q (s.regs.get .rdx) = BitVec.ofNat 64 p.n
  size : (byteView s.mem).read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  literal : Literal p s
  literalAway : (domainRegion c).Disjoint p.uniform

def argState (s : Cpu) := headerState (captured s)

def outFields (n : Nat) (i : Nat) := if i = 0 then 24#64 else BitVec.ofNat 64 n

theorem Arguments.mem (r : Arguments p msg dst s) :
    byteView (argState s).mem =
      writeWords (byteView s.mem) (addr p.uniform.base 8) (outFields p.n) 2 := by
  simp (config := {decide := true}) only [argState,headerState,captured,Regs.get_set_ne,Regs.get_set_same,
    r.outReg,r.length,byteView_write64]
  simp [writeWords,outFields,addr,BitVec.add_assoc]

theorem Arguments.publish (r : Arguments p msg dst s) :
    Writes (byteView s.mem) (byteView (argState s).mem) (addr p.uniform.base 8) 16 ∧ Published p (byteView (argState s).mem) 0 := by
  rw [r.mem]
  have w := Writes.words (byteView s.mem) (addr p.uniform.base 8) (outFields p.n) 2
  have eq := w.word_away (k := 0) (.inl (by decide)) (by decide) (by decide)
  simp only [addr,BitVec.add_zero] at eq
  have word := writeWords_word (byteView s.mem) (addr p.uniform.base 8) (outFields p.n) 2
  refine ⟨w,eq.trans r.size,?_,?_,?_⟩
  · simpa [outFields,addr] using word 0 (by decide) (by decide)
  · simpa [outFields,addr,BitVec.add_assoc] using word 1 (by decide) (by decide)
  · intro j
    have : j.val < 0 := j.isLt
    omega


structure BoundArgs (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst) (s : Cpu) : Prop
    extends Intro p msg s where
  pc : s.rip = addr c.base 40
  dstReg : s.regs.get .rsi = dst.region.base
  tag : dst.Encoded s
  literal : Literal p s

#print axioms capture_run
#print axioms initOutput_run
#print axioms Arguments.mem
#print axioms Arguments.publish

end Crypto.BlsXmd.X86_64
