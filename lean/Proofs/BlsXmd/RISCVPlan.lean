import Proofs.BlsXmd.RISCVWindow
import Proofs.BlsXmd.RISCVCopyTrace
import Proofs.BlsXmd.Stream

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



structure Plan (c : Context) where
  msg : ByteArray
  dst : ByteArray
  n : Nat
  work : Region
  uniform : Region
  sp : Addr
  domain : HashDomain msg dst
  length : n ≤ maxLength
  window : Window c sp work
  workspaceFits : workspace msg.size dst.size ≤ work.bytes
  aligned : uniform.base.toNat % 8 = 0
  valid : uniform.Valid
  capacity : 24+n ≤ uniform.bytes
  outputHeld : ∀ p, uniform.Contains p → c.sc.exclusive p
  separate : uniform.Disjoint work
  outputStack : uniform.Disjoint (stackRegion sp 480)
  saves : (⟨sp,112⟩ : Region).Valid
  saveWork : (⟨sp,112⟩ : Region).Disjoint work
  saveOutput : (⟨sp,112⟩ : Region).Disjoint uniform
  saveStack : (⟨sp,112⟩ : Region).Disjoint (stackRegion sp 480)

variable {c : Context} (p : Plan c)

def Plan.seed (p : Plan c) := sha (seedInput p.msg p.dst p.n)
def Plan.suffix (p : Plan c) := tagged p.dst
def Plan.pre (p : Plan c) := preimage p.seed p.suffix
def Plan.bytes (p : Plan c) := emitted p.seed p.suffix p.n
def Plan.buf (p : Plan c) := addr p.work.base 8
def Plan.data (p : Plan c) := addr p.work.base 368
def Plan.out (p : Plan c) := addr p.uniform.base 24
def Plan.save (p : Plan c) : Region := ⟨p.sp,112⟩

theorem Plan.bound : 691+p.msg.size ≤ p.work.bytes ∧ 385+p.dst.size ≤ p.work.bytes := by
  have cap := p.workspaceFits
  unfold workspace at cap
  omega

theorem Plan.seed_size : p.seed.size = 32 := hash_size _
theorem Plan.suffix_size : p.suffix.size ≤ 256 := Crypto.BlsXmd.suffix_size _
theorem Plan.pre_size (i : Nat) : (p.pre i).size = 33+p.suffix.size :=
  preimage_size _ _ _ p.seed_size

theorem Plan.fits (i : Nat) : Fits p.work.bytes (p.pre i) :=
  (fits_block p.msg p.dst p.n i).monotone p.workspaceFits

theorem Plan.emitted_size (i : Nat) : (p.bytes i).size = written p.n i := Crypto.BlsXmd.emitted_size _ _ _ _

theorem Plan.buf_data : p.buf + 360 = p.data := by
  rw [Plan.buf,Plan.data,addr,addr,BitVec.add_assoc]
  rfl

theorem Plan.advance (i : Nat) : p.bytes (i+1) =
    p.bytes i ++ (sha (p.pre i)).extract 0 (amount p.n i) := append_chunk _ _ _ _

structure Stable (p : Plan c) (s : CPU) : Prop where
  stack : s.reg 2#5 = p.sp
  len : s.reg 19#5 = BitVec.ofNat 64 p.n
  work : s.reg 20#5 = p.buf
  output : s.reg 21#5 = p.out
  data : s.reg 24#5 = p.data
  rights : Rights c.sc s.mem

structure Material (p : Plan c) (m : Arm64.Memory) : Prop where
  seed : Holds m (addr p.work.base 8) p.seed
  suffix : Holds m (addr p.work.base 72) p.suffix
  count : m.read64 (addr p.work.base 336) = BitVec.ofNat 64 p.suffix.size

structure Published (p : Plan c) (m : Arm64.Memory) (i : Nat) : Prop where
  size : m.read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  offset : m.read64 (p.uniform.base+8) = 24#64
  count : m.read64 (p.uniform.base+16) = BitVec.ofNat 64 p.n
  bytes : Holds m p.out (p.bytes i)

variable {p} {s t : CPU} {m u : Arm64.Memory} {i n off : Nat}

theorem Material.same (h : Material p m) (keep : Same m u p.work) : Material p u := by
  have valid := p.window.valid
  have space := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  exact ⟨keep.bytes valid h.seed (by omega),keep.bytes valid h.suffix (by omega),
    (keep.word valid 336 (by omega)).trans h.count⟩

theorem Material.store (h : Material p m)
    (w : Writes m u (addr p.work.base off) n) (fits : off+n ≤ p.work.bytes)
    (sep : 344 ≤ off ∨ (40 ≤ off ∧ off+n ≤ 72)) : Material p u := by
  have small : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have space := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  refine ⟨w.away h.seed (by omega) (by omega) (by omega),
    w.away h.suffix (by omega) (by omega) (by omega),?_⟩
  exact (w.word_away (k := 336) (by omega) (by decide) (by omega)).trans h.count

theorem Published.same (h : Published p m i) (keep : Same m u p.uniform) :
    Published p u i := by
  have fits := p.capacity
  have sz := p.emitted_size i
  have bound : written p.n i ≤ p.n := Nat.min_le_left _ _
  have words := keep.word p.valid
  have first := words 0 (by omega)
  simp [addr] at first
  exact ⟨first.trans h.size,(words 8 (by omega)).trans h.offset,(words 16 (by omega)).trans h.count,
    keep.bytes (i := 24) p.valid h.bytes (by omega)⟩

theorem Published.store (h : Published p m i)
    (w : Writes m u (addr p.work.base off) n) (fits : off+n ≤ p.work.bytes) :
    Published p u i := h.same (w.apart p.window.valid fits p.separate)

#print axioms Plan.bound
#print axioms Plan.seed_size
#print axioms Plan.suffix_size
#print axioms Plan.pre_size
#print axioms Plan.fits
#print axioms Plan.emitted_size
#print axioms Plan.buf_data
#print axioms Plan.advance
#print axioms Material.same
#print axioms Material.store
#print axioms Published.same
#print axioms Published.store

end Crypto.BlsXmd.RISCV64
