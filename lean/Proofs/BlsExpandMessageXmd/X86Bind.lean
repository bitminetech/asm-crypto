import Proofs.BlsExpandMessageXmd.X86Call

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsExpandMessageXmd.X86_64

open Crypto.BlsXmd hiding Path
open Crypto.BlsXmd.X86_64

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

variable {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)


open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Val}

variable (r : Request c s)

include r in
theorem Request.preserved (sent : Sent c s t) {z : Region} (held : ∀ q, z.Contains q → c.sc.shared q) :
    Same (byteView s.mem) (byteView t.mem) z :=
  (r.saved (r.separate held r.stackAuth.slots)).trans (sent.kept r (r.separate held r.innerHeld))

theorem Request.source (ok : route s = .expand) {b : Val} (x : Source c s b)
    (sent : Sent c s t) : (r.input ok x).Encoded t :=
  x.encoded.preserved x.layout x.accessible x.valid (r.preserved sent (z := x.region) x.held)

theorem Request.worker (ok : route s = .expand) (st : Sent c s t) (code : Ready c s) :
    Enter (r.plan ok) (r.input ok r.message) (r.input ok r.tag) t := by
  have lengthReg : lengthRegion t = lengthRegion s := by
    unfold lengthRegion;rw [st.args _ (by decide) (by decide) (by decide)]
  have lit := r.preserved st (z := domainRegion c) r.literalHeld
  have data := lit.bytes (i := 0) r.literalValid (a := oversizeDstPrefix)
    (by simpa [addr] using r.literal) (by change 0+17 ≤ 17;decide)
  refine ⟨st.pc,?_,st.callee r code,st.live,st.direction,
    st.args _ (by decide) (by decide) (by decide),st.args _ (by decide) (by decide) (by decide),
    st.args _ (by decide) (by decide) (by decide),st.args _ (by decide) (by decide) (by decide),
    r.source ok r.message st,r.source ok r.tag st,?_,?_,?_,?_,?_,?_,
    ⟨r.literalValid,r.literalHeld,r.separate r.literalHeld r.scratch.held,?_⟩,
    r.separate r.literalHeld r.uniform.held,r.separate r.literalHeld r.innerHeld⟩
  · change t.regs.get .rsp - 48#64 - 24#64 = stack s - 80#64
    rw [st.sp];bv_omega
  · rw [st.args _ (by decide) (by decide) (by decide)];exact r.lengthAligned
  · rw [lengthReg];exact r.lengthValid
  · rw [lengthReg];exact r.lengthHeld
  · rw [lengthReg];exact r.separate r.lengthHeld r.innerHeld
  · rw [st.args _ (by decide) (by decide) (by decide)]
    change t.mem.readSize .q (s.regs.get .rdx) = BitVec.ofNat 64 (len s).toNat
    rw [BitVec.ofNat_toNat,len,byteView_read64,byteView_read64]
    have eq := (r.preserved st r.lengthHeld).word r.lengthValid 0 (by change 0+8 ≤ 8;decide)
    simpa [lengthRegion,addr] using eq
  · change (byteView t.mem).read64 (s.regs.get .r8) = BitVec.ofNat 64 r.uniform.extent
    rw [← r.uniform.size,BitVec.ofNat_toNat,byteView_read64]
    have a : Same (byteView s.mem) (byteView (front s).mem) r.uniform.region := by
      rw [front,entered_mem]
      exact r.stackAuth.away (fun q h => r.ownOutput q h.symm)
    have b := st.kept r (z := r.uniform.region) (fun q h => r.innerOutput q h.symm)
    simpa [addr,Buffer.region] using (a.trans b).word r.uniform.valid 0 r.uniform.header
  · simpa [addr] using data

#print axioms Request.preserved
#print axioms Request.source
#print axioms Request.worker

end Crypto.BlsExpandMessageXmd.X86_64
