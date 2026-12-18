import Proofs.BlsXmd.RISCVSeal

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


def shortState (s : CPU) :=
  ((s.put 6 (s.reg 20#5+64)).put 28 (s.reg 23#5)).advance 6

def shortEvents (s : CPU) : Events := [[.fetch s.pc 4],[.fetch (s.pc+4) 2]]

theorem short_step (s : CPU) : execute shortTag s = shortState s := by
  simp (config := {decide := true}) [execute,shortTag,shortState,add,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem short_events (s : CPU) : observations shortTag s = shortEvents s := by
  simp (config := {decide := true}) [observations,shortTag,shortEvents,add,mov,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]


def shortLog (p : Plan c) (dst : Input p p.dst) :=
  let pc := addr c.base 174
  [[.fetch pc 4],[.fetch (pc+4) 2]] ++
  copyEvents (addr c.base 180) dst.ptr (addr p.work.base 72) p.dst.size

theorem TagStart.short (r : TagStart p msg dst s) (small : p.dst.size ≤ 255)
    (loaded : c.Ready s) :
    ∃ t, c.Local s (shortLog p dst) t ∧ Frame p s t ∧ TagReady p msg t := by
  have g := r.stable
  have pc := r.pc
  rw [Plan.tagPC,if_pos small] at pc
  let mid := shortState s
  have st : Stable p mid := by
    refine ⟨?_,?_,?_,?_,?_,g.rights⟩
    all_goals simp (config := {decide := true}) [mid,shortState,g.stack,g.len,g.work,g.output,g.data]
  have step := fragment (tag_exact c.image).2.2.1 pc loaded (short_step s) (short_events s)
    (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have plain : Plain s mid := by constructor <;> simp (config := {decide := true}) [mid,shortState]
  have cursor : mid.pc = addr c.base 180 := by
    change s.pc + 6 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  have dest : mid.reg 6#5 = addr p.work.base 72 := by
    simp (config := {decide := true}) only [mid,shortState,reg_put,reg_advance,if_true,if_false]
    rw [g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have src : mid.reg 22#5 = dst.ptr := by simp (config := {decide := true}) [mid,shortState,r.src]
  have size := p.bound
  have fit : 72+p.dst.size ≤ p.work.bytes := by omega
  have count : mid.reg 28#5 = BitVec.ofNat 64 p.dst.size := by
    simp (config := {decide := true}) [mid,shortState,r.size]
  have args := dst.copy st true src dest count fit
  obtain ⟨path,prev⟩ := c.copy .short args cursor (loaded.keep step)
  let out := copied true mid p.dst.size
  change Prefix true mid out p.dst.size p.dst.size at prev
  have w := prev.frame
  rw [dest] at w
  have intro : Intro p msg mid := ⟨st,r.output,by simp (config := {decide := true}) [mid,shortState,r.register],r.message⟩
  have data : dst.Encoded mid := r.data
  have copiedTag := data.copied (dst := true) src prev
  have eq : tag p.dst = p.dst := by rw [tag,if_neg (by omega)]
  have log : shortEvents s ++ copyLog CopySite.short.tag mid p.dst.size = shortLog p dst := by
    simp only [shortEvents,copyLog,CopySite.tag,source,if_true,pc,cursor,show (22 : Reg) = 22#5 by rfl,src,dest]
    rfl
  rw [dest] at copiedTag
  rw [← log]
  refine ⟨out,step.append path,plain.unchanged (p := p) rfl |>.trans
    ((copy_plain prev).work w fit),
    intro.store (st.copied prev) (prev.other 9#5 (by decide) (by decide) (by decide) (by decide))
      w fit,?_,?_,?_⟩
  · rw [prev.finish,cursor,addr,BitVec.add_assoc];rfl
  · rw [eq,prev.other 23#5 (by decide) (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [mid,shortState,r.size]
  · rw [eq];exact copiedTag

theorem short_length (p : Plan c) (dst : Input p p.dst) :
    (shortLog p dst).length = 3+6*p.dst.size := by
  unfold shortLog
  rw [List.length_append,event_count]
  change 2+(1+6*p.dst.size) = _
  omega

#print axioms short_step
#print axioms short_events
#print axioms TagStart.short
#print axioms short_length

end Crypto.BlsXmd.RISCV64
