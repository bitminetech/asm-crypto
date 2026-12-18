import Proofs.BlsXmd.RISCVExpand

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


def sealState (s : CPU) :=
  let a := s.reg 20#5+64+s.reg 23#5
  let m := s.mem.write8 a ((s.reg 23#5).truncate 8)
  let t := ((s.put 5 (s.reg 20#5+64)).put 5 a).write m
  ((t.put 23 (s.reg 23#5+1)).write (m.write64 (s.reg 20#5+328) (s.reg 23#5+1))).advance 16

def sealEvents (s : CPU) : Events :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 2],
    [.fetch (s.pc+6) 4,.write (s.reg 20#5+64+s.reg 23#5) .byte],
    [.fetch (s.pc+10) 2],[.fetch (s.pc+12) 4,.write (s.reg 20#5+328) .double]]

theorem seal_step (s : CPU) : execute sealTag s = sealState s := by
  simp (config := {decide := true}) [execute,sealTag,sealState,add,sb,sd,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem seal_events (s : CPU) : observations sealTag s = sealEvents s := by
  simp (config := {decide := true}) [observations,sealTag,sealEvents,add,sb,sd,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem seal_data (d : ByteArray)
    (data : Holds s.mem (s.reg 20#5+64) (tag d))
    (size : s.reg 23#5 = BitVec.ofNat 64 (tag d).size) :
    Holds (sealState s).mem (s.reg 20#5+64) (tagged d) ∧
    (sealState s).mem.read64 (s.reg 20#5+328) = BitVec.ofNat 64 (tagged d).size := by
  let p := s.reg 20#5+64
  have small := tag_length d
  have data' : Holds (s.mem.write8 (p+s.reg 23#5) ((s.reg 23#5).truncate 8))
      p (tagged d) := by
    rw [size,trunc_nat,suffix_bytes]
    exact append_byte data (by omega) _
  have dst : s.reg 20#5+328 = addr p 264 := by
    unfold p addr
    rw [BitVec.add_assoc]
    rfl
  have valid := suffix_size d
  have mem : (sealState s).mem =
      (s.mem.write8 (p+s.reg 23#5) ((s.reg 23#5).truncate 8)).write64
        (s.reg 20#5+328) (s.reg 23#5+1) := rfl
  rw [mem,dst]
  refine ⟨(Writes.word _ _ _).before data' (by omega) (by decide),?_⟩
  rw [read_word,size,suffix_bytes,ByteArray.size_append,BitVec.ofNat_add]
  rfl

structure Intro (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop where
  stable : Stable p s
  output : Published p s.mem 0
  register : s.reg 9#5 = msg.region.base
  message : msg.Encoded s

structure TagReady (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Intro p msg s where
  pc : s.pc = addr c.base 202
  size : s.reg 23#5 = BitVec.ofNat 64 (tag p.dst).size
  data : Holds s.mem (addr p.work.base 72) (tag p.dst)

def Plan.tagPC (p : Plan c) :=
  if p.dst.size ≤ 255 then addr c.base 174 else addr c.base 74

structure TagStart (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop extends Intro p msg s where
  pc : s.pc = p.tagPC
  src : s.reg 22#5 = dst.ptr
  size : s.reg 23#5 = BitVec.ofNat 64 p.dst.size
  data : dst.Encoded s

theorem Intro.store (h : Intro p msg s) (stable : Stable p t)
    (reg : t.reg 9#5 = s.reg 9#5)
    (w : Writes s.mem t.mem (addr p.work.base i) n) (fit : i+n ≤ p.work.bytes) :
    Intro p msg t :=
  ⟨stable,h.output.store w fit,reg.trans h.register,h.message.store w fit⟩

theorem Intro.hash (h : Intro p msg (c.cpu s)) (run : c.Call s t site a events) :
    Intro p msg (c.cpu t) :=
  ⟨h.stable.returned run,h.output.hash h.stable run,(kept_reg run 9 (by decide)).trans h.register,
    h.message.hash h.stable run⟩

theorem seal_frame (s : CPU) :
    ∃ m, Writes s.mem m (s.reg 20#5+64+s.reg 23#5) 1 ∧
      Writes m (sealState s).mem (s.reg 20#5+328) 8 :=
  ⟨_,Writes.byte _ _ ((s.reg 23#5).truncate 8),
    Writes.word _ _ (s.reg 23#5+1)⟩

theorem TagReady.seal (r : TagReady p msg s) (loaded : c.Ready s) :
    c.Local s (sealEvents s) (sealState s) ∧ Frame p s (sealState s) ∧ Sealed p msg (sealState s) := by
  have g := r.stable
  have cap := p.bound
  have len := tag_length p.dst
  have write := g.rights.store p.window.valid p.window.workHeld
  have slot : s.reg 20#5+64 = addr p.work.base 72 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have suffixAt : s.reg 20#5+64+s.reg 23#5 =
      addr p.work.base (72+(tag p.dst).size) := by
    rw [slot,r.size,addr,BitVec.add_assoc,← BitVec.ofNat_add];rfl
  have count : s.reg 20#5+328 = addr p.work.base 336 := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have fit : 72+(tag p.dst).size+1 ≤ p.work.bytes := by omega
  have room : 336+8 ≤ p.work.bytes := by omega
  have a := write _ 1 fit
  have b := write _ 8 room
  rw [← suffixAt] at a
  rw [← count] at b
  have permit : Permitted s (sealEvents s) := by
    intro e hit
    change e ∈ [Access.write (s.reg 20#5+64+s.reg 23#5) .byte,.write (s.reg 20#5+328) .double] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · simpa [Access.permitted,Width.bytes,Nat.mod_one] using a
    · simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
      exact ⟨by rw [count];exact addr_aligned _ 336 p.window.aligned (by decide),b⟩
  have path := fragment (tag_exact c.image).2.2.2 r.pc loaded (seal_step s) (seal_events s) permit
  obtain ⟨m,w,v⟩ := seal_frame s
  rw [suffixAt] at w
  rw [count] at v
  have plain : Plain s (sealState s) := by constructor <;> simp (config := {decide := true}) [sealState]
  have st : Stable p (sealState s)  := by
    refine ⟨?_,?_,?_,?_,?_,(g.rights.keep w).keep v⟩
    all_goals simp (config := {decide := true}) [sealState,g.stack,g.len,g.work,g.output,g.data]
  have frame (z : Region) (sep : z.Disjoint p.work) : Same s.mem (sealState s).mem z :=
    (w.apart p.window.valid fit sep).trans (v.apart p.window.valid room sep)
  obtain ⟨data,size⟩ := seal_data (s := s) p.dst (by rw [slot];exact r.data) r.size
  rw [slot] at data
  rw [count] at size
  refine ⟨path,⟨plain,fun z _ sep _ => frame z sep⟩,⟨st,r.output.same (frame _ p.separate),data,size⟩,
    ?_,by simp (config := {decide := true}) [sealState,r.register],r.message.keep (frame _ msg.work)⟩
  change s.pc+16 = _
  rw [r.pc,addr,BitVec.add_assoc];rfl

#print axioms seal_step
#print axioms seal_events
#print axioms seal_data
#print axioms Intro.store
#print axioms Intro.hash
#print axioms seal_frame
#print axioms TagReady.seal

end Crypto.BlsXmd.RISCV64
