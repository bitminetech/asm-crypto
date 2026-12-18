import Proofs.BlsXmd.RISCVSeedTail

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

def messageState (s : CPU) :=
  let off := s.mem.read64 (s.reg 9#5+8)
  let t := ((s.put 6 (s.reg 24#5+64)).put 7 off).put 28 (s.mem.read64 (s.reg 9#5+16))
  (t.put 7 (off+s.reg 9#5)).advance 14

def messageEvents (s : CPU) : Events :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4,.read (s.reg 9#5+8) .double],
    [.fetch (s.pc+8) 4,.read (s.reg 9#5+16) .double],[.fetch (s.pc+12) 2]]

theorem message_step (s : CPU) : execute loadMessage s = messageState s := by
  simp (config := {decide := true}) [execute,loadMessage,messageState,ld,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem message_events (s : CPU) : observations loadMessage s = messageEvents s := by
  simp (config := {decide := true}) [observations,loadMessage,messageEvents,ld,add,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

variable {msg : Input p p.msg}

structure Reading (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 248
  message : msg.Encoded s
  zeros : Holds s.mem p.data zeroBlock
  src : s.reg 7#5 = msg.ptr
  dest : s.reg 6#5 = addr p.work.base 432
  msgLen : s.reg 28#5 = BitVec.ofNat 64 p.msg.size

theorem Padded.load (r : Padded p msg s) (loaded : c.Ready s) :
    c.Local s (messageEvents s) (messageState s) ∧ Frame p s (messageState s) ∧
    Reading p msg (messageState s) := by
  have h := r.stable
  obtain ⟨off,len⟩ := msg.words h.rights
  rw [← r.register] at off len
  have permit : Permitted s (messageEvents s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 9#5+8) .double,.read (s.reg 9#5+16) .double] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
    · exact ⟨by rw [r.register];exact addr_aligned _ 8 msg.aligned (by decide),off⟩
    · exact ⟨by rw [r.register];exact addr_aligned _ 16 msg.aligned (by decide),len⟩
  have path := fragment (seed_exact c.image).2.2.1 r.pc loaded (message_step s) (message_events s) permit
  have plain : Plain s (messageState s) := by
    constructor <;> simp (config := {decide := true}) [messageState]
  have stable : Stable p (messageState s) := by
    refine ⟨?_,?_,?_,?_,?_,h.rights⟩
    all_goals simp (config := {decide := true}) [messageState,h.stack,h.len,h.work,h.output,h.data]
  have enc : EncodedByteList s.mem msg.region.base msg.list := r.message
  refine ⟨path,plain.unchanged rfl,⟨stable,r.output,r.suffix,r.count⟩,?_,r.message,r.zeros,?_,?_,?_⟩
  · change s.pc+14 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [messageState,reg_advance,reg_put,if_true,if_false]
    erw [BitVec.add_comm,r.register,enc.offset];rfl
  · simp (config := {decide := true}) only [messageState,reg_advance,reg_put,if_true,if_false]
    rw [h.data,Plan.data,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [messageState,reg_advance,reg_put,if_true,if_false]
    rw [r.register];exact enc.count

theorem Reading.copy (r : Reading p msg s) (loaded : c.Ready s) :
    let t := copied false s p.msg.size
    c.Local s (copyLog false s p.msg.size) t ∧ Frame p s t ∧ Message p t := by
  have room := p.bound
  have bound := p.domain.msg
  have fit : 432+p.msg.size ≤ p.work.bytes := by omega
  have args := msg.copy r.stable false r.src r.dest r.msgLen fit
  obtain ⟨path,prev⟩ := c.copy .message args r.pc loaded
  change Prefix false s (copied false s p.msg.size) p.msg.size p.msg.size at prev
  have w := prev.frame
  rw [r.dest] at w
  have tag := r.toTagged.store (r.stable.copied prev) w (by decide) fit
  refine ⟨path,(copy_plain prev).work w fit,tag,?_,?_,?_⟩
  · rw [prev.finish,r.pc,addr,BitVec.add_assoc];rfl
  · rw [prev.dest,toAddr,r.dest,addr_add]
  · have left := w.away (k := 368) r.zeros (.inl (by decide)) (by decide) (by omega)
    have right := r.message.copied (dst := false) r.src prev
    rw [r.dest] at right
    apply Holds.append left
    rw [addr_add];exact right

def SeedLog (p : Plan c) (msg : Input p p.msg) (events : Events) : Prop :=
  ∃ s t u v w,
    Sealed p msg s ∧ Padded p msg t ∧ Reading p msg u ∧ Message p v ∧ Measured p w ∧
    events = p.wordLog false 8 ++ messageEvents t ++ copyLog false u p.msg.size ++ putLenEvents v ++
      copyLog false w p.suffix.size

theorem Sealed.prepare (r : Sealed p msg s) (loaded : c.Ready s) :
    ∃ t log, c.Local s log t ∧ Frame p s t ∧ SeedReady p t ∧ SeedLog p msg log := by
  obtain ⟨_,a,f,padded⟩ := r.pad loaded
  obtain ⟨b,g,reading⟩ := padded.load (loaded.keep a)
  have first := a.append b
  obtain ⟨d,h,message⟩ := reading.copy (loaded.keep first)
  have second := first.append d
  obtain ⟨e,k,measured⟩ := message.length (loaded.keep second)
  have third := second.append e
  obtain ⟨v,l,ready⟩ := measured.seal (loaded.keep third)
  exact ⟨_,_,third.append v,(((f.trans g).trans h).trans k).trans l,ready,s,_,_,_,_,
    r,padded,reading,message,measured,rfl⟩

theorem SeedLog.length (log : SeedLog p msg events) :
    events.length = 47+6*p.msg.size+6*p.suffix.size := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := log
  simp only [List.length_append,copyLog,event_count]
  change 34+4+(1+6*p.msg.size)+7+(1+6*p.suffix.size) = _
  omega

#print axioms message_step
#print axioms message_events
#print axioms Padded.load
#print axioms Reading.copy
#print axioms Sealed.prepare
#print axioms SeedLog.length

end Crypto.BlsXmd.RISCV64
