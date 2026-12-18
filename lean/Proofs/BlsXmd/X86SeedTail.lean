import Proofs.BlsXmd.X86Length
import Proofs.BlsXmd.X86First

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

def lengthState (s : Cpu) := putBytes (forLength s)

def Plan.lengthLog (p : Plan c) :=
  record (addr c.base 241) putLength ([]::[]::lengthRows (addr p.work.base (432+p.msg.size)))

theorem length_run (live : s.ms = none) :
    X86.run putLength s = lengthState s ∧
    rangeEvents putLength s = record s.rip putLength ([]::[]::lengthRows (s.regs.get .rdi)) := by
  obtain ⟨run,seen⟩ := mov_shr live
  obtain ⟨finish,last⟩ := bytes_run (s := forLength s) live
  rw [← List.take_append_drop 2 putLength,runJoin,rangeEvents_append,seen,run,finish,last]
  refine ⟨rfl,?_⟩
  simp (config := {decide := true}) [record,putLength,forLength,Regs.get_set_ne,BitVec.add_assoc]

theorem Message.length (h : Message p s) (ready : Loaded c s) :
    Path c s p.lengthLog (lengthState s) ∧ Frame p s (lengthState s) ∧
    WithTag p (lengthState s) ∧ (lengthState s).rip = addr c.base 261 ∧
    (lengthState s).regs.get .rdi = addr p.work.base (368+(withLength p.msg p.n).size) ∧
    Holds (byteView (lengthState s).mem) p.data (withLength p.msg p.n) := by
  obtain ⟨run,seen⟩ := length_run h.live
  have cap := p.bound
  have limit : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have perm : ∀ d ∈ ([]::[]::lengthRows (s.regs.get .rdi)).flatten, Granted c.auth d := by
    intro d hit
    rw [h.dest] at hit
    simp [lengthRows] at hit
    rcases hit with rfl|rfl|rfl
    · exact p.window.writeByte (by omega)
    · change Granted _ (wb (addr (addr _ _) 1))
      rw [addr_add];exact p.window.writeByte (by omega)
    · change Granted _ (wb (addr (addr _ _) 2))
      rw [addr_add];exact p.window.writeByte (by omega)
  have path := ready.worker.recorded (checked_putLength_241 c.image) h.pc
    (by rw [run];exact h.live) seen perm
  rw [run,h.pc,h.dest] at path
  have g := h.stable
  have stable : Stable p (lengthState s) := by
    refine ⟨?_,?_,?_,?_,path.df.trans g.direction⟩
    all_goals simp (config := {decide := true}) [lengthState,putBytes,forLength,Regs.get_set_ne,
      g.stack,g.len,g.work,g.output]
  have tag : Tagged p (lengthState s) := by
    simpa (config := {decide := true}) [Tagged,lengthState,putBytes,forLength,Regs.get_set_ne] using h.tag
  have eq : byteView (lengthState s).mem =
      ARM64.triple (byteView s.mem) (addr p.work.base (432+p.msg.size))
        (UInt8.ofNat (p.n/256)) (UInt8.ofNat p.n) 0 := by
    simp (config := {decide := true}) only [lengthState,putBytes,forLength,Regs.get_set_ne,Regs.get_set_same,
      g.len,h.dest,byteView_write,highReg_byte _ p.length,trunc_nat]
    rfl
  have w : Writes (byteView s.mem) (byteView (lengthState s).mem) (addr p.work.base (432+p.msg.size)) 3 := by
    rw [eq];exact triple_frame _ _ _ _ _
  have fit : 432+p.msg.size+3 ≤ p.work.bytes := by omega
  refine ⟨path,Frame.work w fit,h.toWithTag.store stable tag h.live w (by omega) fit,?_,?_,?_⟩
  · change s.rip+6#64+14#64 = _
    rw [h.pc,addr,BitVec.add_assoc,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [lengthState,putBytes,forLength,Regs.get_set_ne,
      Regs.get_set_same,h.dest,length_size]
    change addr (addr _ _) 3 = _
    rw [addr_add,show 432+p.msg.size+3 = 368+(67+p.msg.size) by omega]
  · have size : (zeroBlock ++ p.msg).size = 64+p.msg.size := by rw [ByteArray.size_append];rfl
    have left := w.away (k := 368) h.data (.inl (by omega)) (by omega) (by omega)
    apply Holds.append left
    rw [addr_add,size,← Nat.add_assoc,eq]
    exact triple_data _ _ _ _ _

#print axioms length_run
#print axioms Message.length

end Crypto.BlsXmd.X86_64
