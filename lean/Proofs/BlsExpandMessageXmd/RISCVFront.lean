import Proofs.BlsExpandMessageXmd.RISCVRequest

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsExpandMessageXmd.RISCV64

open Crypto.BlsXmd
open Crypto.BlsXmd.RISCV64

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



variable {c : Context} {s t u : CPU} {i j n : Nat}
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



open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Addr}


variable {v w : CPU} {d : Context}

theorem save_writes (s : CPU) :
    Writes s.mem (start s).mem (addr (slots s).base 0) 104 := by
  rw [start,enteredFrame_memory]
  exact Writes.words _ _ _ 13

variable (r : Request c s)
include r

theorem Request.saved {z : Region} (sep : z.Disjoint (slots s)) : Same s.mem (start s).mem z :=
  (save_writes s).apart r.slotsValid (by change 0+104 ≤ 112;decide) sep

theorem Request.slot_align : (slots s).base.toNat % 8 = 0 := by
  have fit := r.stackFits
  have align := r.window.stack
  unfold nested at align
  unfold slots
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at align ⊢
  omega

theorem Request.spill (g : Rights c.sc t.mem) (saving : Bool) (pc : Addr)
    (items : List FrameSlot) (valid : ∀ x ∈ items, x.index < 13) :
    Permitted t (spillEvents .key saving (slots s).base pc items) := by
  induction items generalizing pc with
  | nil => intro e hit;change e ∈ ([] : List Access) at hit;contradiction
  | cons slot tail ih =>
    have bound := valid slot (by simp)
    have fit : 0+8*slot.index+8 ≤ (slots s).bytes := by change _ ≤ 112;omega
    have align := addr_aligned _ (0+8*slot.index) r.slot_align (by omega)
    intro e hit
    rw [spillEvents,accesses,List.flatMap_cons,List.mem_append] at hit
    rcases hit with first | rest
    · simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton] at first
      subst e
      cases saving
      · simp only [Bool.false_eq_true,if_false,Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
        exact ⟨align,g.load r.slotsValid (fun q hit => .inr (r.slotsHeld q hit)) _ 8 fit⟩
      · simp only [if_true,Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
        exact ⟨align,g.store r.slotsValid r.slotsHeld _ 8 fit⟩
    · exact ih _ (fun x hx => valid x (by simp [hx])) e rest


theorem Request.save_run (loaded : Ready c s) :
    Local c s (prologueEvents .key s.pc (s.reg 2#5)) (start s) := by
  have pc : s.pc = addr (target c) 0 := by rw [r.pc];simp [addr]
  refine fragment fragments.1 pc loaded (save_step _) (save_events _) ?_
  exact r.spill r.rights true _ _ (by decide +kernel)

omit r in
theorem Source.fit {base : Addr} (x : Source c s base) : 24 ≤ x.extent := by
  have h := x.layout
  obtain ⟨a,_,b,_⟩ := h
  have size := x.accessible
  omega

theorem Request.readable : Readable (start s) := by
  have rights := r.rights.keep (save_writes s)
  have m := rights.load r.message.valid (fun q h => .inl (r.message.held q h)) 16 8 (Source.fit r.message)
  have d := rights.load r.tag.valid (fun q h => .inl (r.tag.held q h)) 16 8 (Source.fit r.tag)
  have n := rights.load r.lengthValid (fun q h => .inl (r.lengthHeld q h)) 0 8 (by change 0+8 ≤ 8;decide)
  have w := rights.load r.scratch.valid (fun q h => .inr (r.scratch.held q h)) 0 8 r.scratch.header
  have u := rights.load r.uniform.valid (fun q h => .inr (r.uniform.held q h)) 0 8 r.uniform.header
  simp only [lengthRegion,addr,BitVec.add_zero] at n w u
  constructor
  all_goals rw [start,enteredFrame_reg _ _ _ (by decide)]
  all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
  · exact ⟨addr_aligned _ 16 r.message.aligned (by decide),m⟩
  · exact ⟨addr_aligned _ 16 r.tag.aligned (by decide),d⟩
  · exact ⟨r.lengthAligned,n⟩
  · exact ⟨r.scratch.aligned,w⟩
  · exact ⟨r.uniform.aligned,u⟩

theorem Request.kept_length : len (start s) = len s := by
  have eq := (r.saved (r.separate r.lengthHeld r.slotsHeld)).word r.lengthValid 0 (by change 0+8 ≤ 8;decide)
  simp only [addr,lengthRegion,BitVec.add_zero] at eq
  rw [len,start,enteredFrame_reg _ _ _ (by decide)]
  exact eq

theorem Request.kept_size : outSize (start s) = outSize s := by
  have eq := (r.saved (z := r.uniform.region) (fun q h => r.ownOutput q h.symm)).word
    r.uniform.valid 0 r.uniform.header
  simp only [addr,BitVec.add_zero] at eq
  rw [outSize,start,enteredFrame_reg _ _ _ (by decide)]
  exact eq

theorem Request.route_eq : route (start s) = route s := by
  have m := (r.saved (r.separate (a := r.message.region) r.message.held r.slotsHeld)).word
    r.message.valid 16 (Source.fit r.message)
  have d := (r.saved (r.separate (a := r.tag.region) r.tag.held r.slotsHeld)).word
    r.tag.valid 16 (Source.fit r.tag)
  have w := (r.saved (z := r.scratch.region) (fun q h => r.ownWork q h.symm)).word
    r.scratch.valid 0 r.scratch.header
  simp only [addr,BitVec.add_zero] at w
  rw [route,route,r.kept_length,r.kept_size]
  simp (config := {decide := true}) only [msg,dst,work,start,enteredFrame_reg]
  exact congrArg₂ (fun pair cap => path pair.1 pair.2 (len s) cap (outSize s))
    (congrArg₂ Prod.mk m d) w

#print axioms save_writes
#print axioms Request.saved
#print axioms Request.slot_align
#print axioms Request.spill
#print axioms Request.save_run
#print axioms Source.fit
#print axioms Request.readable
#print axioms Request.kept_length
#print axioms Request.kept_size
#print axioms Request.route_eq

end Crypto.BlsExpandMessageXmd.RISCV64
