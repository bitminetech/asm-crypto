import Proofs.BlsXmd.X86Prefix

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

def longState (s : Cpu) : Cpu :=
  {s with regs := (s.regs.set .rsi (s.regs.get .r15)).set .rcx (s.regs.get .r8)
          rip := s.rip+6#64}

def longCount (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rdx (s.regs.get .r8+17#64)
          rip := s.rip+4#64}

theorem long_run (live : s.ms = none) : X86.run longArgs s = longState s ∧
    rangeEvents longArgs s = record s.rip longArgs [[],[]] := by
  simp (disch := exact live) only [longArgs,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,move_q]
  simp (config := {decide := true}) [longState,Regs.get_set_ne,BitVec.add_assoc,
    localAccesses,dataAccesses,operandAccess]

theorem long_count (live : s.ms = none) : X86.run oversizeLength s = longCount s ∧
    rangeEvents oversizeLength s = record s.rip oversizeLength [[]] := by
  simp [oversizeLength,X86.run,lea_q _ _ _ _ _ live,longCount,rangeEvents,
    record,localAccesses,dataAccesses]

def Input.oversizeLog (x : Input p a) :=
  record (addr c.base 81) longArgs [[],[]] ++ x.log 87 385 ++
    record (addr c.base 89) oversizeLength [[]]

def Plan.longInput (p : Plan c) := oversizeDstPrefix ++ p.dst

theorem Prefixed.copy (r : Prefixed p msg dst s) (loaded : Loaded c s) :
    ∃ t, Path c s dst.oversizeLog t ∧ Frame p s t ∧ Intro p msg t ∧
      Packet c p.sp p.work t .dst p.longInput := by
  obtain ⟨run,seen⟩ := long_run r.live
  have first := loaded.worker.recorded (checked_longArgs_81 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp)
  rw [run,r.pc] at first
  have g := r.stable
  have h : Stable p (longState s) := by
    constructor <;> simp (config := {decide := true}) [longState,Regs.get_set_ne,g.stack,g.len,g.output,
      g.work,g.direction]
  have pos : (longState s).rip = addr c.base 87 := by
    change s.rip+6#64 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  have src : (longState s).regs.get .rsi = dst.ptr := by
    simp (config := {decide := true}) [longState,Regs.get_set_ne,r.src]
  have dest : (longState s).regs.get .rdi = addr p.work.base 385 := by
    simp (config := {decide := true}) [longState,Regs.get_set_ne,r.dest]
  have count : (longState s).regs.get .rcx = BitVec.ofNat 64 p.dst.size := by
    simp [longState,r.size]
  have fit := p.bound.2
  have data : dst.Encoded (longState s) := r.data
  obtain ⟨t,path,res,w,bytes⟩ := data.copy (loaded.keep first) h r.live (checked_copyByte_87 c.image)
    (by decide) pos src dest count fit
  have write : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 385) p.dst.size := w
  have prev := first.append path
  have pc : t.rip = addr c.base 89 := by rw [res.next,pos,addr,BitVec.add_assoc];rfl
  obtain ⟨finish,rows⟩ := long_count res.live
  have last := (loaded.worker.keep prev).recorded (checked_oversizeLength_89 c.image) pc
    (by rw [finish];exact res.live) rows (by simp)
  rw [finish,pc] at last
  have prior := h.copy res
  have stable : Stable p (longCount t) := by
    constructor <;> simp (config := {decide := true}) [longCount,Regs.get_set_ne,prior.stack,prior.len,
      prior.output,prior.work,prior.direction]
  have keep : (longCount t).regs.get .rbx = s.regs.get .rbx := by
    simp (config := {decide := true}) only [longCount,Regs.get_set_ne]
    rw [res.other _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [longState,Regs.get_set_ne]
  refine ⟨_,prev.append last,Frame.work write fit,r.toIntro.store stable res.live keep write fit,
    (fits_dst p.domain).monotone p.workspaceFits,stable.stack,stable.work,?_,res.live,?_,?_⟩
  · change t.rip+4#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  · rw [longCount,Regs.get_set_same,res.other _ (by decide) (by decide) (by decide),
      Plan.longInput,oversize_size,BitVec.ofNat_add,BitVec.add_comm]
    simp (config := {decide := true}) [longState,Regs.get_set_ne,r.size]
  · have limit : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
    have left := write.away (k := 368) r.literal (.inl (by decide)) (by decide) (by omega)
    apply Holds.append left
    rw [addr_add];exact bytes

#print axioms long_run
#print axioms long_count
#print axioms Prefixed.copy

end Crypto.BlsXmd.X86_64
