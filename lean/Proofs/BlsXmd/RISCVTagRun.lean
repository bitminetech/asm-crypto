import Proofs.BlsXmd.RISCVShort
import Proofs.BlsXmd.RISCVOversize

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute_append observations_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data read_slice)
variable {seed : Bool}


open Crypto.BlsXmd.ARM64 (zeroBlock withLength length_size triple_frame triple_data trunc_nat)
open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte read_word)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}


def hashedLog (_p : Plan c) : Events :=
  let pc := addr c.base 168
  [[.fetch pc 4],[.fetch (pc+4) 2]]

def hashedState (s : CPU) := (s.put 23 32).advance 34

theorem hashed_step (s : CPU) : execute hashedTag s = hashedState s := by
  simp (config := {decide := true}) [execute,hashedTag,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,hashedState]
  all_goals simp [CPU.advance,CPU.put,BitVec.add_assoc,show s.reg 0#5 = 0#64 from rfl]

theorem hashed_return (h : Intro p msg (c.cpu s))
    (call : c.Call s t .dst p.longInput events) (big : 255 < p.dst.size)
    (loaded : ReadyCode c t) :
    ∃ out, Path c t (hashedLog p) out ∧ Frame p (c.cpu t) (c.cpu out) ∧
      TagReady p msg (c.cpu out) := by
  have intro := h.hash call
  have g := intro.stable
  obtain ⟨pc,digest⟩ := call.returned h.stable
  have here : (c.cpu t).pc = addr c.base 168 := pc
  have log : observations hashedTag (c.cpu t) = hashedLog p := by
    rw [hashedLog,← here];rfl
  let after := hashedState (c.cpu t)
  have st : Stable p after := by
    refine ⟨?_,?_,?_,?_,?_,g.rights⟩
    all_goals simp (config := {decide := true}) [after,hashedState,g.stack,g.len,g.work,g.output,g.data]
  have plain : Plain (c.cpu t) after := by
    constructor <;> simp (config := {decide := true}) [after,hashedState]
  have path := fragment (tag_exact c.image).2.1 here loaded.worker_view (hashed_step (c.cpu t)) log
    (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have result : TagReady p msg after := by
    refine ⟨⟨st,intro.output,?_,intro.message⟩,?_,?_,?_⟩
    · simp (config := {decide := true}) [after,hashedState,intro.register]
    · change (c.cpu t).pc+34 = _
      rw [here,addr,BitVec.add_assoc];rfl
    · simp (config := {decide := true}) [after,hashedState,tag_size,big]
    · rw [tag,if_pos big];exact digest
  obtain ⟨out,run,eq⟩ := loaded.realize path
  refine ⟨out,run,?_,?_⟩
  · rw [← eq];exact plain.unchanged rfl
  · rw [← eq];exact result

def PrefixLog (p : Plan c) (dst : Input p p.dst) (events : Events) : Prop :=
  ∃ s, s.pc = addr c.base 74 ∧ s.reg 24#5 = p.data ∧
    events = prefixEvents s ++ copyEvents (addr c.base 112) dst.ptr
      (addr p.work.base 385) p.dst.size

theorem TagStart.long (r : TagStart p msg dst (c.cpu s)) (big : 255 < p.dst.size)
    (lit : Literal p (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t head call, Path c s (head ++ call ++ hashedLog p) t ∧
      Frame p (c.cpu s) (c.cpu t) ∧ TagReady p msg (c.cpu t) ∧
      PrefixLog p dst head ∧ HashLog p .dst (17+p.dst.size) call := by
  obtain ⟨first,f,pre⟩ := r.prefixed big lit loaded.worker_view
  obtain ⟨second,g,intro,ready⟩ := pre.copy (loaded.worker_view.keep first)
  have pc := r.pc
  rw [Plan.tagPC,if_neg (by omega)] at pc
  have log : PrefixLog p dst (prefixEvents (c.cpu s) ++
      copyLog true (prefixResult (c.cpu s)) p.dst.size) := by
    refine ⟨_,pc,r.stable.data,?_⟩
    simp only [copyLog,source,if_true,pre.pc,show (22 : Reg) = 22#5 by rfl,pre.src,pre.dest]
  obtain ⟨mid,path,eq⟩ := loaded.realize (first.append second)
  have frame := f.trans g
  rw [eq] at intro ready frame
  obtain ⟨hash,events,jump,call⟩ := intro.stable.invoke .dst
    ((fits_dst p.domain).monotone p.workspaceFits) ready.1 ready.2.1 ready.2.2 (loaded.keep path)
  have setup := path.append jump
  obtain ⟨out,ret,endFrame,result⟩ := hashed_return intro call big (loaded.keep setup)
  exact ⟨out,_,events,setup.append ret,(frame.trans (call_frame intro.stable call)).trans endFrame,
    result,log,mid,hash,p.longInput,call,ready.1,intro.stable,oversize_size⟩

inductive TagTrace (p : Plan c) (dst : Input p p.dst) : Events → Prop where
  | short (small : p.dst.size ≤ 255) : TagTrace p dst (shortLog p dst)
  | long {head call} (big : 255 < p.dst.size) (pre : PrefixLog p dst head)
      (hash : HashLog p .dst (17+p.dst.size) call) : TagTrace p dst (head ++ call ++ hashedLog p)

theorem TagStart.run (r : TagStart p msg dst (c.cpu s)) (lit : Literal p (c.cpu s))
    (loaded : ReadyCode c s) :
    ∃ t trace, Path c s trace t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      TagReady p msg (c.cpu t) ∧ TagTrace p dst trace := by
  by_cases small : p.dst.size ≤ 255
  · obtain ⟨mid,path,frame,ready⟩ := r.short small loaded.worker_view
    obtain ⟨out,run,eq⟩ := loaded.realize path
    subst mid
    exact ⟨out,_,run,frame,ready,.short small⟩
  · have big := Nat.lt_of_not_ge small
    obtain ⟨out,head,call,path,frame,ready,log,hash⟩ := r.long big lit loaded
    exact ⟨out,_,path,frame,ready,.long big log hash⟩

#print axioms hashed_step
#print axioms hashed_return
#print axioms TagStart.long
#print axioms TagStart.run

end Crypto.BlsXmd.RISCV64
