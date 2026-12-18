import Proofs.BlsXmd.RISCVClip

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

open Crypto.BlsXmd.ARM64 (append_byte trunc_nat read_word)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

def Plan.selectLog (p : Plan c) (i : Nat) : Events :=
  measureEvents (addr c.base 454) ++
    if p.n-32* i < 32 then [] else [[.fetch (addr c.base 466) 2]]

def Plan.clipLog (p : Plan c) (i : Nat) : Events :=
  p.selectLog i ++ publishEvents (addr c.base 468)

theorem Hashed.select (h : Hashed p s i) (loaded : c.Ready s) :
    c.Local s (p.selectLog i) (selected s) := by
  have path := fragment (output_exact c.image).1 h.pc loaded (clip_step s) (clip_events s)
    (by intro e hit; change e ∈ ([] : List Access) at hit; contradiction)
  have pos := position p.n i h.active
  have len := p.length
  unfold maxLength at len
  have small : written p.n i ≤ p.n := Nat.min_le_left _ _
  have rem : (remainderBytes s).toNat = p.n-32* i := by
    rw [remainderBytes,h.stable.len,h.position,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) small,
      BitVec.toNat_ofNat,pos,Nat.mod_eq_of_lt (by omega)]
  rw [h.pc] at path
  unfold Plan.selectLog
  by_cases b : (remainderBytes s).toNat < 32
  · rw [if_pos (rem ▸ b),List.append_nil]
    simpa only [measured,selected,if_pos b] using path
  · rw [if_neg (by rwa [← rem])]
    have pc : (measured s).pc = addr c.base 466 := by
      rw [measured,if_neg b]
      change s.pc+12#64 = _
      rw [h.pc,addr,BitVec.add_assoc];rfl
    have obs : observations fullBlock (measured s) = [[.fetch (addr c.base 466) 2]] := by
      rw [← pc];rfl
    exact path.append (fragment (output_exact c.image).2.1 pc (loaded.keep path)
      (full_step s b) obs (by intro e hit; change e ∈ ([] : List Access) at hit;contradiction))

structure OutputReady (p : Plan c) (s : CPU) (i : Nat) : Prop where
  stable : Stable p s
  material : Material p s.mem
  output : Published p s.mem i
  active : i < rounds p.n
  counter : s.reg 25#5 = BitVec.ofNat 64 (i+1)
  position : s.reg 26#5 = BitVec.ofNat 64 (written p.n (i+1))
  digest : Holds s.mem (addr p.work.base 40) (sha (p.pre i))
  pc : s.pc = addr c.base 478
  count : s.reg 28#5 = BitVec.ofNat 64 (amount p.n i)
  src : s.reg 7#5 = addr p.work.base 40
  dest : s.reg 6#5 = addr p.uniform.base (24+written p.n i)

theorem Hashed.clip (h : Hashed p s i) (loaded : c.Ready s) :
    c.Local s (p.clipLog i) (clipped s) ∧ Frame p s (clipped s) ∧ OutputReady p (clipped s) i := by
  have g := h.stable
  have run := h.select loaded
  have pc : (selected s).pc = addr c.base 468 := by
    unfold selected
    split <;> change s.pc+14#64 = _ <;> rw [h.pc,addr,BitVec.add_assoc] <;> rfl
  have obs := publish_events (selected s)
  rw [pc] at obs
  have path := run.append (fragment (output_exact c.image).2.2.1 pc (loaded.keep run)
    (publish_step _) obs (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction))
  obtain ⟨count,dest,src,pos⟩ := clip_progress s p.n i p.length h.active g.len h.position
  have reg (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (d : r ≠ 7#5) (e : r ≠ 26#5) (f : r ≠ 28#5) :
      (clipped s).reg r = s.reg r := by
    by_cases z : r = 0#5
    · subst r;rfl
    unfold clipped published selected
    split <;> simp [a,b,d,e,f,z]
  have mem : (clipped s).mem = s.mem := by unfold clipped published selected; split <;> rfl
  have plain : Plain s (clipped s) := by constructor <;> apply reg <;> decide
  have stable : Stable p (clipped s) := by
    refine ⟨?_,?_,?_,?_,?_,by rw [mem];exact g.rights⟩
    all_goals rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact g.stack | exact g.len | exact g.work | exact g.output | exact g.data
  refine ⟨path,plain.unchanged mem,stable,by rw [mem];exact h.material,by rw [mem];exact h.output,h.active,?_,pos,by rw [mem];exact h.digest,
    ?_,count,?_,?_⟩
  · rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide)];exact h.counter
  · change (selected s).pc+10#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl
  · rw [src,g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  · rw [dest,g.output,Plan.out,addr_add]

theorem amount_size (p : Plan c) (i : Nat) :
    ((sha (p.pre i)).extract 0 (amount p.n i)).size = amount p.n i := by
  rw [ByteArray.size_extract,hash_size]
  unfold amount
  omega

theorem OutputReady.args (h : OutputReady p s i) : CopyArgs false s (amount p.n i) := by
  have len : amount p.n i ≤ 32 := Nat.min_le_right _ _
  have cap := p.capacity
  have room := p.bound
  have size : written p.n i + amount p.n i ≤ p.n := by
    rw [← copy_count];exact Nat.min_le_left _ _
  have src := regionSlice_inside p.work 40 (amount p.n i) p.window.valid (by omega)
  have dst := regionSlice_inside p.uniform (24+written p.n i) (amount p.n i) p.valid (by omega)
  exact Protected.copy h.stable.rights p.window.valid p.valid
    (fun q x => .inr (p.window.workHeld q x)) p.outputHeld h.src h.dest h.count
    (by omega) (by omega) (by omega) (fun q g => p.separate q ⟨dst q g.2,src q g.1⟩)

#print axioms Hashed.select
#print axioms Hashed.clip
#print axioms amount_size
#print axioms OutputReady.args

end Crypto.BlsXmd.RISCV64
