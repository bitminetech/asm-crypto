import Proofs.BlsXmd.RISCVStack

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


open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)
def lengthRegion (s : CPU) : Region := ⟨s.reg 12#5,8⟩

structure Enter (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop where
  pc : s.pc = c.base
  stack : s.reg 2#5 - 112#64 = p.sp
  align : (s.reg 12#5).toNat % 8 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  held : ∀ q, p.save.Contains q → c.sc.exclusive q
  access : Rights c.sc s.mem
  msgReg : s.reg 10#5 = msg.region.base
  dstReg : s.reg 11#5 = dst.region.base
  workReg : s.reg 13#5 = p.work.base
  outReg : s.reg 14#5 = p.uniform.base
  message : msg.Encoded s
  tag : dst.Encoded s
  lengthValid : (lengthRegion s).Valid
  lengthHeld : ∀ q, (lengthRegion s).Contains q → c.sc.shared q
  lengthAway : (lengthRegion s).Disjoint p.save
  length : s.mem.read64 (s.reg 12#5) = BitVec.ofNat 64 p.n
  size : s.mem.read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  literal : Literal p s
  literalAway : (domainRegion c).Disjoint p.uniform
  literalSave : (domainRegion c).Disjoint p.save


def start (s : CPU) := enteredFrame .key s

theorem Enter.save_writes (r : Enter p msg dst s) :
    Writes s.mem (start s).mem (addr p.save.base 0) 104 := by
  rw [start,enteredFrame_memory]
  have eq : s.reg 2#5 - BitVec.ofNat 64 HmacRoutine.key.frameSize +
      BitVec.ofNat 64 HmacRoutine.key.savedOffset = addr p.save.base 0 := by
    change s.reg 2#5-112#64+0#64 = _
    rw [r.stack];rfl
  rw [eq]
  exact Writes.words _ _ _ 13

theorem Enter.saved (r : Enter p msg dst s) : Arguments p msg dst (start s) := by
  have w := r.save_writes
  have same (z : Region) (sep : z.Disjoint p.save) : Same s.mem (start s).mem z :=
    w.apart (w := p.save) p.saves (by change 0+104 ≤ 112;decide) sep
  have rights := r.access.keep w
  have literal := same _ r.literalSave
  have data := literal.bytes (i := 0) r.literal.valid (a := oversizeDstPrefix)
    (by simpa [addr] using r.literal.data) (by change 0+17 ≤ 17;decide)
  have reg (i : Reg) (n : i ≠ 2#5) : (start s).reg i = s.reg i := enteredFrame_reg .key s i n
  refine ⟨?_,(enteredFrame_sp .key s).trans r.stack,rights,(reg _ (by decide)).trans r.msgReg,
    (reg _ (by decide)).trans r.dstReg,(reg _ (by decide)).trans r.workReg,
    (reg _ (by decide)).trans r.outReg,r.message.keep (same _ msg.saved),r.tag.keep (same _ dst.saved),
    ?_,?_,?_,?_,⟨r.literal.aligned,r.literal.valid,r.literal.held,r.literal.apart,
    by simpa [addr] using data⟩,r.literalAway⟩
  · rw [start,enteredFrame_pc,r.pc];rfl
  · rw [reg _ (by decide)];exact r.align
  · have g := rights.load r.lengthValid (fun q h => .inl (r.lengthHeld q h)) 0 8
      (by change 0+8 ≤ 8;decide)
    simp only [lengthRegion,addr,BitVec.add_zero] at g
    rw [reg _ (by decide)];exact g
  · have eq := (same _ r.lengthAway).word r.lengthValid 0 (by change 0+8 ≤ 8;decide)
    simp [addr,lengthRegion] at eq
    rw [reg _ (by decide)];exact eq.trans r.length
  · have room := p.capacity
    have eq := (same p.uniform (fun q g => p.saveOutput q g.symm)).word p.valid 0 (by omega)
    simp [addr] at eq
    exact eq.trans r.size

def enterEvents (s : CPU) :=
  prologueEvents .key s.pc (s.reg 2#5) ++ argEvents (start s) ++ tagTestEvents (argState (start s))

theorem Enter.enter (r : Enter p msg dst (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t, Path c s (enterEvents (c.cpu s)) t ∧ Frame p (start (c.cpu s)) (c.cpu t) ∧
      TagStart p msg dst (c.cpu t) ∧ Literal p (c.cpu t) := by
  have pc : (c.cpu s).pc = addr c.base 0 := by rw [r.pc];simp [addr]
  have init := fragment (entry_exact c.image).1 pc loaded.worker_view (save_step _) (save_events _)
    (save_permit r.access r.held r.stack)
  obtain ⟨step,f,ready⟩ := r.saved.bind (loaded.worker_view.keep init)
  have joined := init.append step
  obtain ⟨test,g,tag,lit⟩ := ready.test (loaded.worker_view.keep joined)
  obtain ⟨out,run,eq⟩ := loaded.realize (joined.append test)
  refine ⟨out,run,?_,?_,?_⟩ <;> rw [← eq]
  · exact f.trans g
  · exact tag
  · exact lit

#print axioms Enter.save_writes
#print axioms Enter.saved
#print axioms Enter.enter

end Crypto.BlsXmd.RISCV64
