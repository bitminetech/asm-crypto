import Proofs.BlsExpandMessageXmd.RISCVFront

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

def headLog (c : Context) (s : CPU) :=
  prologueEvents .key s.pc (s.reg 2#5) ++ gateTrace (target c) s (route s)

theorem gate_registers (s : CPU) (base : Addr) (k : Route) :
    gateTrace base (start s) k = gateTrace base s k := by
  cases k <;> simp (config := {decide := true}) only [gateTrace,lengthTrace,countsTrace,
    fixedTrace,scratchTrace,outputTrace,start,enteredFrame_reg]

theorem Request.head (r : Request c s) (loaded : Ready c s) :
    ∃ t, Local c s (headLog c s) t ∧ Kept (start s) t ∧
      t.pc = addr (target c) (destination (route s)) := by
  have saved := r.save_run loaded
  have pc : (start s).pc = addr (target c) 28 := by rw [start,enteredFrame_pc,r.pc];rfl
  obtain ⟨t,run,keep,pos⟩ := gate_run r.readable pc (loaded.keep saved)
  rw [gate_registers,r.route_eq] at run
  rw [r.route_eq] at pos
  exact ⟨_,saved.append run,keep,pos⟩

def link (c : Context) := addr (target c) 86
def jumpState (c : Context) (s : CPU) := setPc (s.put 1 (link c)) c.base
def jumpLog (c : Context) : Events := [[.fetch (addr (target c) 82) 4]]

theorem jump_step (pc : s.pc = addr (target c) 82) : execute jump s = jumpState c s := by
  have back : s.pc + (-3986#64) = c.base := by
    rw [pc,addr,target,Part.address,BitVec.add_assoc,BitVec.add_assoc];bv_omega
  have ret : s.pc + 4#64 = link c := by rw [pc,link,addr,BitVec.add_assoc];rfl
  change setPc (s.put 1 (s.pc+4#64)) (s.pc+(-3986#64)) = _
  rw [ret,back];rfl

structure Sent (c : Context) (s t : CPU) : Prop where
  pc : t.pc = c.base
  ra : t.reg 1#5 = link c
  aligned : (t.reg 1#5).toNat % 2 = 0
  sp : t.reg 2#5 = (slots s).base
  mem : t.mem = (start s).mem
  args : ∀ r : Reg, 10 ≤ r.toNat → r.toNat ≤ 14 → t.reg r = s.reg r
  plain : Plain s t

theorem jump_kept (c : Context) (t : CPU) (r : Reg) (a : r ≠ 1#5) :
    (jumpState c t).reg r = t.reg r := by
  by_cases h : r = 0#5
  · subst r;rfl
  simp [jumpState,setPc_reg,a,h]

theorem Kept.sent (k : Kept (start s) t) (pc : t.pc = addr (target c) 82) (loaded : Ready c t) :
    Local c t (jumpLog c) (jumpState c t) ∧ Sent c s (jumpState c t) := by
  have obs : observations jump t = jumpLog c := by rw [jumpLog,← pc];rfl
  have run := fragment fragments.2.2.2.2.2.2.1 pc loaded (jump_step pc) obs
    (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have keep (r : Reg) (a : r ≠ 1#5) (b : r ≠ 5#5) (d : r ≠ 6#5) (e : r ≠ 22#5) :
      (jumpState c t).reg r = (start s).reg r :=
    (jump_kept c t r a).trans (k.reg r b d e)
  have ra : (jumpState c t).reg 1#5 = link c := by simp (config := {decide := true}) [jumpState,setPc_reg]
  refine ⟨run,rfl,ra,?_,(keep _ (by decide) (by decide) (by decide) (by decide)).trans
    (enteredFrame_sp .key s),k.mem,?_,?_⟩
  · have even : (target c).toNat % 2 = 0 := loaded.grants.1
    rw [ra,link,addr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · intro r lo hi
    exact (keep r (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)).trans
      (enteredFrame_reg .key s _ (by bv_omega))
  · constructor <;> exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans
      (enteredFrame_reg .key s _ (by decide))

#print axioms gate_registers
#print axioms Request.head
#print axioms jump_step
#print axioms jump_kept
#print axioms Kept.sent

end Crypto.BlsExpandMessageXmd.RISCV64
