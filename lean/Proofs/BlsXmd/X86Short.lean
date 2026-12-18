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

def shortState (s : Cpu) : Cpu :=
  {s with regs := ((s.regs.set .rdi (s.regs.get .r13+64#64)).set .rsi (s.regs.get .r15)).set
            .rcx (s.regs.get .r8)
          rip := s.rip+10#64}

theorem short_run (live : s.ms = none) : X86.run shortArgs s = shortState s ∧
    rangeEvents shortArgs s = record s.rip shortArgs [[],[],[]] := by
  simp (disch := exact live) only [shortArgs,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,lea_q,move_q]
  simp (config := {decide := true}) [shortState,Regs.get_set_ne,BitVec.add_assoc,
    localAccesses,dataAccesses,operandAccess]

def Input.shortLog (x : Input p a) :=
  record (addr c.base 136) shortArgs [[],[],[]] ++ x.log 146 72

theorem TagStart.short (r : TagStart p msg dst s) (small : p.dst.size ≤ 255)
    (loaded : Loaded c s) :
    ∃ t, Path c s dst.shortLog t ∧ Frame p s t ∧ TagReady p msg t := by
  have pc := r.pc
  rw [Plan.tagPC,if_pos small] at pc
  obtain ⟨run,seen⟩ := short_run r.live
  have first := loaded.worker.recorded (checked_shortArgs_136 c.image) pc
    (by rw [run];exact r.live) seen (by simp)
  rw [run,pc] at first
  have g := r.stable
  have h : Stable p (shortState s) := by
    constructor <;> simp (config := {decide := true}) [shortState,Regs.get_set_ne,g.stack,g.len,g.output,
      g.work,g.direction]
  have pos : (shortState s).rip = addr c.base 146 := by
    change s.rip+10#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  have src : (shortState s).regs.get .rsi = dst.ptr := by
    simp (config := {decide := true}) [shortState,Regs.get_set_ne,r.src]
  have dest : (shortState s).regs.get .rdi = addr p.work.base 72 := by
    simp (config := {decide := true}) [shortState,Regs.get_set_ne,g.work,Plan.buf,addr,BitVec.add_assoc]
  have count : (shortState s).regs.get .rcx = BitVec.ofNat 64 p.dst.size := by
    simp [shortState,r.size]
  have cap := p.bound
  have fit : 72+p.dst.size ≤ p.work.bytes := by omega
  have data : dst.Encoded (shortState s) := r.data
  obtain ⟨t,path,res,w,bytes⟩ := data.copy (loaded.keep first) h r.live (checked_copyByte_146 c.image)
    (by decide) pos src dest count fit
  have write : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 72) p.dst.size := w
  have keep : t.regs.get .rbx = s.regs.get .rbx := by
    rw [res.other _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [shortState,Regs.get_set_ne]
  have eq : tag p.dst = p.dst := by rw [tag,if_neg (by omega)]
  refine ⟨_,first.append path,Frame.work write fit,
    r.toIntro.store (h.copy res) res.live keep write fit,?_,?_,?_⟩
  · rw [res.next,pos,addr,BitVec.add_assoc];rfl
  · rw [eq,res.other _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [shortState,Regs.get_set_ne,r.size]
  · rw [eq];exact bytes

#print axioms short_run
#print axioms TagStart.short

end Crypto.BlsXmd.X86_64
