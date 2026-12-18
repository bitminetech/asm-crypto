import Proofs.BlsXmd.X86Record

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

def headerRows (p : Val) : Rows := [[],[],[wr p],[wr (p+8)],[wr (p+16)]]

def header (s : Cpu) : Cpu :=
  let p := s.regs.get .r13 + 336#64
  let n := s.regs.get .rdx
  {s with regs := (s.regs.set .rdi p).set .rax (n+24)
          rip := s.rip + 26#64
          mem := ((s.mem.writeSize .q p (n+24)).writeSize .q (p+8) 24).writeSize .q (p+16) n}

theorem header_run (live : s.ms = none) : X86.run packet s = header s := by
  simp only [packet,X86.run,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [lea_q,store_imm_q,store_reg_q]
  simp (config := {decide := true}) [header, Regs.get_set_ne,BitVec.add_assoc]

theorem header_events (live : s.ms = none) :
    rangeEvents packet s = record s.rip packet (headerRows (s.regs.get .r13 + 336#64)) := by
  simp (disch := exact live) only [packet,record,headerRows,rangeEvents,lea_q,store_imm_q,store_reg_q]
  simp (config := {decide := true}) [wr,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

theorem header_memory (s : Cpu) :
    byteView (header s).mem = headerMem (byteView s.mem) (s.regs.get .r13+336#64) (s.regs.get .rdx) := by
  simp only [header,headerMem,byteView_write64]
  rfl

def HashSite.dest : HashSite → List Instr
  | .seed => seedDest
  | .block => roundDest
  | .dst => longDest

def HashSite.args (site : HashSite) (s : Cpu) : Cpu :=
  {header s with regs := (header s).regs.set .rsi (s.regs.get .r13 + BitVec.ofNat 64 (site.outOff-8))
                 rip := s.rip + 30#64}

theorem HashSite.dest_run (site : HashSite) (live : s.ms = none) :
    X86.run site.dest (header s) = site.args s := by
  have h : (header s).ms = none := live
  cases site <;> simp only [dest,seedDest,roundDest,longDest,X86.run,List.foldl_cons,List.foldl_nil,
    lea_q _ _ _ _ _ h]
  all_goals simp (config := {decide := true}) [args,header,outOff,Regs.get_set_ne,BitVec.add_assoc]

theorem HashSite.dest_events (site : HashSite) :
    rangeEvents site.dest (header s) = record (header s).rip site.dest [[]] := by
  cases site <;> rfl

theorem HashSite.check (site : HashSite) (i : Image) :
    checkSequence (.worker i) (site.offset-30) packet = true ∧
    checkSequence (.worker i) (site.offset-4) site.dest = true := by
  cases site
  · exact ⟨checked_packet_93 i,checked_longDest_119 i⟩
  · exact ⟨checked_packet_283 i,checked_seedDest_309 i⟩
  · exact ⟨checked_packet_441 i,checked_roundDest_467 i⟩

structure Packet (c : Context) (sp : Val) (w : Region) (s : Cpu) (site : HashSite)
    (a : ByteArray) : Prop where
  fit : Fits w.bytes a
  stack : s.regs.get .rsp = sp
  work : s.regs.get .r13 = addr w.base 8
  pc : s.rip = addr c.base (site.offset-30)
  live : s.ms = none
  count : s.regs.get .rdx = BitVec.ofNat 64 a.size
  data : Holds (byteView s.mem) (addr w.base 368) a

theorem Packet.pointer (p : Packet c sp w s site a) : s.regs.get .r13 + 336#64 = addr w.base 344 := by
  rw [p.work,addr,BitVec.add_assoc];rfl

theorem Packet.allowed (p : Packet c sp w s site a) (win : Window c sp w) :
    ∀ d ∈ (headerRows (s.regs.get .r13+336#64)).flatten, Granted c.auth d := by
  have h : 344 + (24+a.size) ≤ w.bytes := p.fit.extent
  rw [p.pointer]
  intro d mem
  simp only [headerRows,List.flatten_cons,List.nil_append,List.cons_append,List.flatten_nil,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact win.write (by omega)
  · rw [addr,BitVec.add_assoc];exact win.write (n := 352) (by omega)
  · rw [addr,BitVec.add_assoc];exact win.write (n := 360) (by omega)

def HashSite.headerLog (site : HashSite) (base work : Val) :=
  record (addr base (site.offset-30)) packet (headerRows (addr work 344)) ++
  record (addr base (site.offset-4)) site.dest [[]]

theorem Packet.run (p : Packet c sp w s site a) (win : Window c sp w) (ready : Loaded c s) :
    Path c s (site.headerLog c.base w.base) (site.args s) := by
  have code := site.check c.image
  have first := ready.worker.recorded code.1 p.pc
    (by rw [header_run p.live]; exact p.live) (header_events p.live) (p.allowed win)
  rw [header_run p.live,p.pc,p.pointer] at first
  have pc : (header s).rip = addr c.base (site.offset-4) := by
    change s.rip + 26#64 = _
    rw [p.pc,addr,BitVec.add_assoc]
    cases site <;> rfl
  have last := (ready.worker.keep first).recorded code.2 pc
    (by rw [site.dest_run p.live]; exact p.live) site.dest_events (by simp)
  rw [site.dest_run p.live,pc] at last
  exact .append first last

#print axioms header_run
#print axioms header_events
#print axioms header_memory
#print axioms HashSite.dest_run
#print axioms HashSite.dest_events
#print axioms HashSite.check
#print axioms Packet.pointer
#print axioms Packet.allowed
#print axioms Packet.run

end Crypto.BlsXmd.X86_64
