import Proofs.BlsXmd.X86Arguments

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

def Plan.argLog (p : Plan c) (len : Val) :=
  record (addr c.base 14) capture (captureRows len) ++
    record (addr c.base 28) initOutput (outputRows p.uniform.base)

theorem Literal.keep (lit : Literal p s) (same : Same (byteView s.mem) (byteView t.mem) (domainRegion c)) :
    Literal p t := by
  have stayed := same.bytes (i := 0) lit.valid (a := oversizeDstPrefix)
    (by simpa [addr] using lit.data) (by change 0+17 ≤ 17;decide)
  exact ⟨lit.valid,lit.held,lit.apart,by simpa [addr] using stayed⟩

theorem Arguments.bind (r : Arguments p msg dst s) (loaded : Loaded c s) :
    Path c s (p.argLog (s.regs.get .rdx)) (argState s) ∧ Frame p s (argState s) ∧
    BoundArgs p msg dst (argState s) := by
  obtain ⟨run,seen⟩ := capture_run r.live
  have path := loaded.worker.recorded (checked_capture_14 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp [captureRows,r.lengthRead])
  rw [run,r.pc] at path
  have pc : (captured s).rip = addr c.base 28 := by
    change s.rip+14#64 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  have out : (captured s).regs.get .r8 = p.uniform.base := by
    simp (config := {decide := true}) [captured,Regs.get_set_ne,r.outReg]
  have cap := p.capacity
  have first : Granted c.auth (wr (p.uniform.base+8#64)) :=
    Context.write (off := 8) p.outputHeld p.valid (by omega)
  have second : Granted c.auth (wr (p.uniform.base+16#64)) :=
    Context.write (off := 16) p.outputHeld p.valid (by omega)
  obtain ⟨finish,rows⟩ := initOutput_run (s := captured s) r.live
  have last := (loaded.worker.keep path).recorded (checked_initOutput_28 c.image) pc
    (by rw [finish];exact r.live) rows (by simp [outputRows,out,first,second])
  rw [finish,pc,out] at last
  obtain ⟨w,header⟩ := r.publish
  have fit : 8+16 ≤ p.uniform.bytes := by omega
  have stable : Stable p (argState s) := by
    constructor <;> simp (config := {decide := true}) [argState,headerState,captured,Regs.get_set_ne,
      r.sp,r.length,r.workReg,r.outReg,r.direction,Plan.buf,Plan.out,addr]
  refine ⟨path.append last,Frame.output w fit,
    ⟨stable,r.live,header,?_,r.message.keep (w.apart p.valid fit msg.uniform)⟩,?_,?_,
    r.tag.keep (w.apart p.valid fit dst.uniform),r.literal.keep (w.apart p.valid fit r.literalAway)⟩
  · simp (config := {decide := true}) [argState,headerState,captured,Regs.get_set_ne,r.msgReg]
  · change (captured s).rip+12#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) [argState,headerState,captured,Regs.get_set_ne,r.dstReg]

#print axioms Literal.keep
#print axioms Arguments.bind

end Crypto.BlsXmd.X86_64
