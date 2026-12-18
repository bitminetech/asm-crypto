import Proofs.BlsXmd.X86Short
import Proofs.BlsXmd.X86Oversize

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

def hashedState (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r8 32#64,rip := s.rip+20#64}

theorem hashed_run (live : s.ms = none) (can : canonical (s.rip+20#64) = true) :
    X86.run longDone s = hashedState s ∧
    rangeEvents longDone s = record s.rip longDone [[],[]] := by
  simp only [longDone,X86.run,List.foldl_cons,List.foldl_nil,rangeEvents,record,move_imm_d _ _ _ _ live]
  rw [jump_run _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp [hashedState,BitVec.add_assoc,localAccesses,dataAccesses,operandAccess]

def hashedLog (_p : Plan c) := record (addr c.base 128) longDone [[],[]]

theorem hashed_return (h : Intro p msg s) (call : Called c p.sp p.work s t .dst p.longInput ev)
    (path : Path c s ev t) (big : 255 < p.dst.size) (loaded : Loaded c t) :
    Path c t (hashedLog p) (hashedState t) ∧ Frame p t (hashedState t) ∧
      TagReady p msg (hashedState t) := by
  have intro := h.hash call path
  have g := intro.stable
  have pc : t.rip = addr c.base 128 := call.pc
  have can : canonical (t.rip+20#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact loaded.canonical (k := 148) (by decide)
  obtain ⟨run,seen⟩ := hashed_run intro.live can
  have last := loaded.worker.recorded (checked_longDone_128 c.image) pc
    (by rw [run];exact intro.live) seen (by simp)
  rw [run,pc] at last
  have st : Stable p (hashedState t) := by
    constructor <;> simp (config := {decide := true}) [hashedState,Regs.get_set_ne,
      g.stack,g.len,g.work,g.output,g.direction]
  refine ⟨last,Frame.unchanged rfl,⟨st,intro.live,intro.output,?_,intro.message⟩,?_,?_,?_⟩
  · simp (config := {decide := true}) [hashedState,Regs.get_set_ne,intro.register]
  · change t.rip+20#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  · simp [hashedState,tag_size,big]
  · rw [tag,if_pos big];exact call.data

inductive TagTrace (p : Plan c) (dst : Input p p.dst) : List Event → Prop where
  | short (small : p.dst.size ≤ 255) : TagTrace p dst dst.shortLog
  | long {call} (big : 255 < p.dst.size) (hash : HashLog p .dst (17+p.dst.size) call) :
      TagTrace p dst (p.literalLog ++ dst.oversizeLog ++ call ++ hashedLog p)

theorem TagStart.run (r : TagStart p msg dst s) (lit : Literal p s) (loaded : Loaded c s) :
    ∃ t trace, Path c s trace t ∧ Frame p s t ∧ TagReady p msg t ∧ TagTrace p dst trace := by
  by_cases small : p.dst.size ≤ 255
  · obtain ⟨out,path,frame,ready⟩ := r.short small loaded
    exact ⟨out,_,path,frame,ready,.short small⟩
  have big := Nat.lt_of_not_ge small
  obtain ⟨_,first,f,pre⟩ := r.prefixed big lit loaded
  obtain ⟨_,second,g,intro,ready⟩ := pre.copy (loaded.keep first)
  have before := first.append second
  obtain ⟨_,_,jump,call⟩ := ready.execute p.window (loaded.keep before)
  have setup := before.append jump
  obtain ⟨ret,endFrame,result⟩ := hashed_return intro call jump big (loaded.keep setup)
  exact ⟨_,_,setup.append ret,((f.trans g).trans (Frame.hash call)).trans endFrame,
    result,.long big ⟨_,_,_,call,oversize_size⟩⟩

#print axioms hashed_run
#print axioms hashed_return
#print axioms TagStart.run

end Crypto.BlsXmd.X86_64
