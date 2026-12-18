import Proofs.BlsXmd.X86Seal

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

def domainRegion (c : Context) : Region := ⟨addr c.base 48456,17⟩

structure Literal (p : Plan c) (s : Cpu) : Prop where
  valid : (domainRegion c).Valid
  held : ∀ q, (domainRegion c).Contains q → c.sc.shared q
  apart : (domainRegion c).Disjoint p.work
  data : Holds (byteView s.mem) (domainRegion c).base oversizeDstPrefix

structure Prefixed (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : Cpu) : Prop extends Intro p msg s where
  pc : s.rip = addr c.base 81
  src : s.regs.get .r15 = dst.ptr
  size : s.regs.get .r8 = BitVec.ofNat 64 p.dst.size
  dest : s.regs.get .rdi = addr p.work.base 385
  literal : Holds (byteView s.mem) p.data oversizeDstPrefix
  data : dst.Encoded s

def literalState (s : Cpu) : Cpu :=
  {s with regs := ((s.regs.set .rdi (s.regs.get .r13+360#64)).set .rsi (s.rip+48396#64)).set
            .rcx 17#64
          rip := s.rip+19#64}

theorem literal_lea (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.lea .q .rsi {ripRel := true,disp := 48382#64},7⟩ s =
      {s with regs := s.regs.set .rsi (s.rip+48389#64),rip := s.rip+7#64} := by
  simp [X86.step,Cpu.stopped,live,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView,BitVec.add_assoc]

theorem literal_run (live : s.ms = none) : X86.run loadPrefix s = literalState s ∧
    rangeEvents loadPrefix s = record s.rip loadPrefix [[],[],[]] := by
  simp (disch := exact live) only [loadPrefix,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,lea_q,literal_lea,move_imm_d]
  simp [literalState,BitVec.add_assoc,localAccesses,dataAccesses,operandAccess]

def Plan.literalLog (p : Plan c) :=
  record (addr c.base 60) loadPrefix [[],[],[]] ++
    copyEvents (addr c.base 79) (domainRegion c).base p.data 17

theorem TagStart.prefixed (r : TagStart p msg dst s) (big : 255 < p.dst.size)
    (text : Literal p s) (loaded : Loaded c s) :
    ∃ t, Path c s p.literalLog t ∧ Frame p s t ∧ Prefixed p msg dst t := by
  have pc := r.pc
  rw [Plan.tagPC,if_neg (by omega)] at pc
  obtain ⟨run,seen⟩ := literal_run r.live
  have live : (literalState s).ms = none := by simp only [literalState,r.live]
  have first := loaded.worker.recorded (checked_loadPrefix_60 c.image) pc
    (by rw [run];exact live) seen (by simp)
  rw [run,pc] at first
  have g := r.stable
  have h : Stable p (literalState s) := by
    constructor <;> simp (config := {decide := true}) [literalState,Regs.get_set_ne,g.stack,g.len,g.output,
      g.work,g.direction]
  have pos : (literalState s).rip = addr c.base 79 := by
    change s.rip+19#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  have src : (literalState s).regs.get .rsi = addr (domainRegion c).base 0 := by
    simp (config := {decide := true}) [literalState,Regs.get_set_ne,pc,domainRegion,addr,BitVec.add_assoc]
  have dest : (literalState s).regs.get .rdi = addr p.work.base 368 := by
    simp (config := {decide := true}) [literalState,Regs.get_set_ne,g.work,Plan.buf,addr,BitVec.add_assoc]
  have count : (literalState s).regs.get .rcx = BitVec.ofNat 64 17 := by simp [literalState]
  have cap := p.bound
  have fit : 368+17 ≤ p.work.bytes := by omega
  have inside := regionSlice_inside (domainRegion c) 0 17 text.valid (by change 0+17 ≤ 17;decide)
  have writable := regionSlice_inside p.work 368 17 p.window.valid fit
  obtain ⟨t,path,res,w⟩ := move_bytes (loaded.keep first) (checked_copyByte_79 c.image) (by decide)
    pos live h.direction text.valid p.window.valid (fun q hit => .inl (text.held q hit))
    p.window.workHeld src dest count (by change 0+17 ≤ 17;decide) fit (by decide)
    (fun q hit => text.apart q ⟨inside q hit.1,writable q hit.2⟩)
  have zero : addr (domainRegion c).base 0 = (domainRegion c).base := by simp [addr]
  rw [zero] at src path
  have write : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 368) 17 := by
    simp only [literalState] at w
    exact w
  have keep : t.regs.get .rbx = s.regs.get .rbx := by
    rw [res.other _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [literalState,Regs.get_set_ne]
  refine ⟨_,first.append path,Frame.work write fit,
    r.toIntro.store (h.copy res) res.live keep write fit,?_,?_,?_,?_,?_,r.data.store write fit⟩
  · rw [res.next,pos,addr,BitVec.add_assoc];rfl
  · rw [res.other _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [literalState,Regs.get_set_ne,r.src]
  · rw [res.other _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [literalState,Regs.get_set_ne,r.size]
  · rw [res.destination,dest,addr,BitVec.add_assoc];rfl
  · rw [Plan.data,← dest]
    apply CopyResult.data (a := oversizeDstPrefix) res
    rw [src];simp only [literalState];exact text.data

#print axioms literal_lea
#print axioms literal_run
#print axioms TagStart.prefixed

end Crypto.BlsXmd.X86_64
