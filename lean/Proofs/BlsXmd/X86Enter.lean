import Proofs.BlsXmd.X86ArgumentRun
import Proofs.BlsXmd.X86Branch
import Proofs.BlsXmd.X86Restore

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

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

def lengthRegion (s : Cpu) : Region := ⟨s.regs.get .rdx,8⟩
def linkage (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩

structure Enter (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst) (s : Cpu) : Prop where
  pc : s.rip = c.base
  stack : callerStack s 24#64 = p.sp
  saved : Stack c s
  live : s.ms = none
  direction : s.flags.df = false
  msgReg : s.regs.get .rdi = msg.region.base
  dstReg : s.regs.get .rsi = dst.region.base
  workReg : s.regs.get .rcx = p.work.base
  outReg : s.regs.get .r8 = p.uniform.base
  message : msg.Encoded s
  tag : dst.Encoded s
  align : (s.regs.get .rdx).toNat % 8 = 0
  lengthValid : (lengthRegion s).Valid
  lengthHeld : ∀ q, (lengthRegion s).Contains q → c.sc.shared q
  lengthAway : (lengthRegion s).Disjoint p.save
  length : s.mem.readSize .q (s.regs.get .rdx) = BitVec.ofNat 64 p.n
  size : (byteView s.mem).read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  literal : Literal p s
  literalAway : (domainRegion c).Disjoint p.uniform
  literalSave : (domainRegion c).Disjoint p.save

def entered (s : Cpu) := enteredCaller s 24#64 4

theorem Enter.base (r : Enter p msg dst s) : p.sp + 24#64 = savedBase s := by
  rw [← r.stack,callerStack,BitVec.sub_add_cancel,savedBase]

theorem Enter.spills (r : Enter p msg dst s) : p.spills = savedRegion s := by
  change (⟨p.sp + 24#64,56⟩ : Region) = _
  rw [r.base];rfl

theorem Enter.away (r : Enter p msg dst s) {z : Region} (sep : z.Disjoint p.save) :
    Same (byteView s.mem) (byteView (entered s).mem) z := by
  rw [entered,entered_mem]
  apply r.saved.away
  rw [← r.spills]
  exact fun q hit => sep q ⟨hit.1,p.spillInside _ hit.2⟩

theorem Enter.arguments (r : Enter p msg dst s) (df : (entered s).flags.df = false) :
    Arguments p msg dst (entered s) := by
  have st := entered_caller_state s 24#64 4
  have regs : (entered s).regs = s.regs.set .rsp p.sp := by rw [entered,st.2.2.1,r.stack]
  have len := (r.away r.lengthAway).word r.lengthValid 0 (by change 0+8 ≤ 8;decide)
  have cap := p.capacity
  have out := (r.away (z := p.uniform) (fun _ h => p.saveOutput _ h.symm)).word p.valid 0 (by omega)
  have read := Context.read (r := lengthRegion s) (fun q h => .inl (r.lengthHeld q h))
    r.lengthValid (off := 0) (n := 8) (by change 0+8 ≤ 8;decide)
  simp only [addr,lengthRegion,BitVec.add_zero] at len out read
  refine ⟨?_,?_,st.1.trans r.live,df,?_,?_,?_,?_,r.message.keep (r.away msg.saved),
    r.tag.keep (r.away dst.saved),?_,?_,out.trans r.size,r.literal.keep (r.away r.literalSave),r.literalAway⟩
  · rw [entered,st.2.1,r.pc];rfl
  · rw [regs,Regs.get_set_same]
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide),r.msgReg]
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide),r.dstReg]
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide),r.workReg]
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide),r.outReg]
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide)];exact read
  · rw [regs,Regs.get_set_ne _ _ _ _ (by decide),byteView_read64]
    have a := r.length
    rw [byteView_read64] at a
    exact len.trans a

def Plan.entryLog (p : Plan c) (dst : Input p p.dst) (len : Val) :=
  record c.base enterWorker (saveRows (p.sp+24#64)) ++ p.argLog len ++ dst.testLog

theorem Enter.enter (r : Enter p msg dst s) (loaded : Loaded c s) :
    ∃ t, Path c s (p.entryLog dst (s.regs.get .rdx)) t ∧ Frame p (entered s) t ∧
      TagStart p msg dst t ∧ Literal p t := by
  have pc : s.rip = addr c.base 0 := by rw [r.pc];simp [addr]
  have first := r.saved.save loaded.worker (checked_enterWorker_0 c.image) pc r.live
  have args := r.arguments (first.df.trans r.direction)
  obtain ⟨second,f,ready⟩ := args.bind (loaded.keep first)
  have prev := first.append second
  obtain ⟨last,g,result,lit⟩ := ready.test (loaded.keep prev)
  have reg : (entered s).regs.get .rdx = s.regs.get .rdx := by
    rw [entered,(entered_caller_state _ _ _).2.2.1,Regs.get_set_ne _ _ _ _ (by decide)]
  rw [reg,r.pc,← r.base] at prev
  exact ⟨_,prev.append last,f.trans g,result,lit⟩

#print axioms Enter.base
#print axioms Enter.spills
#print axioms Enter.away
#print axioms Enter.arguments
#print axioms Enter.enter

end Crypto.BlsXmd.X86_64
