import Proofs.BlsXmd.X86Input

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

variable {msg : Input p p.msg}

def messageState (s : Cpu) : Cpu :=
  let base := s.regs.get .rbx
  let off := s.mem.readSize .q (base+8#64)
  let n := s.mem.readSize .q (base+16#64)
  {s with regs := (((s.regs.set .rdi (s.regs.get .rcx)).set .rsi off).set .rsi (off+base)).set .rcx n
          rip := s.rip+14#64
          flags := Flags.add .q off base s.flags}

def messageRows (base : Val) : Rows := [[],[rd (base+8#64)],[],[rd (base+16#64)]]

theorem message_run (live : s.ms = none) : X86.run messageArgs s = messageState s ∧
    rangeEvents messageArgs s = record s.rip messageArgs (messageRows (s.regs.get .rbx)) := by
  simp (disch := exact live) only [messageArgs,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,messageRows,move_q,readQ,addRR]
  simp (config := {decide := true}) [messageState,Regs.get_set_ne,BitVec.add_assoc,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,rd]

def Input.messageLog (x : Input p a) :=
  record (addr c.base 225) messageArgs (messageRows x.region.base) ++ x.log 239 432

structure Message (p : Plan c) (s : Cpu) : Prop extends WithTag p s where
  pc : s.rip = addr c.base 241
  dest : s.regs.get .rdi = addr p.work.base (432+p.msg.size)
  data : Holds (byteView s.mem) p.data (zeroBlock ++ p.msg)

theorem Padded.copy (r : Padded p msg s) (ready : Loaded c s) :
    ∃ t, Path c s msg.messageLog t ∧ Frame p s t ∧ Message p t := by
  obtain ⟨run,seen⟩ := message_run r.live
  have cap := msg.extent
  have readOff : Granted c.auth (rd (msg.region.base+8#64)) := msg.read (i := 8) (by omega)
  have readLen : Granted c.auth (rd (msg.region.base+16#64)) := msg.read (i := 16) (by omega)
  have first := ready.worker.recorded (checked_messageArgs_225 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp [messageRows,r.register,readOff,readLen])
  rw [run,r.pc,r.register] at first
  have g := r.stable
  have h : Stable p (messageState s) := by
    refine ⟨?_,?_,?_,?_,first.df.trans g.direction⟩
    all_goals simp (config := {decide := true}) [messageState,Regs.get_set_ne,g.stack,g.len,g.output,g.work]
  have tag : Tagged p (messageState s) := by
    simpa (config := {decide := true}) [Tagged,messageState,Regs.get_set_ne] using r.tag
  have pc : (messageState s).rip = addr c.base 239 := by
    change s.rip+14#64 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  have enc : EncodedByteList (byteView s.mem) msg.region.base msg.list := r.message
  have src : (messageState s).regs.get .rsi = msg.ptr := by
    simp (config := {decide := true}) only [messageState,Regs.get_set_ne,Regs.get_set_same,
      r.register,byteView_read64]
    erw [BitVec.add_comm,enc.offset];rfl
  have dst : (messageState s).regs.get .rdi = addr p.work.base 432 := by
    simp (config := {decide := true}) [messageState,Regs.get_set_ne,r.dest]
  have len : (messageState s).regs.get .rcx = BitVec.ofNat 64 p.msg.size := by
    simp only [messageState,Regs.get_set_same,r.register,byteView_read64]
    exact enc.count
  have room := p.bound
  have bound : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have fit : 432+p.msg.size ≤ p.work.bytes := by omega
  have data : msg.Encoded (messageState s) := r.message
  obtain ⟨t,path,res,w,bytes⟩ := data.copy (ready.keep first) h r.live (checked_copyByte_239 c.image)
    (by decide) pc src dst len fit
  have write : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 432) p.msg.size := w
  refine ⟨_,first.append path,Frame.work write fit,
    r.toWithTag.store (h.copy res) (tag.copy res) res.live write (by decide) fit,?_,?_,?_⟩
  · rw [res.next,pc,addr,BitVec.add_assoc];rfl
  · rw [res.destination,dst,addr,BitVec.add_assoc,← BitVec.ofNat_add];rfl
  · have left := write.away (k := 368) r.zeros (.inl (by decide)) (by decide) (by omega)
    apply Holds.append left
    rw [addr_add];exact bytes

#print axioms message_run
#print axioms Padded.copy

end Crypto.BlsXmd.X86_64
