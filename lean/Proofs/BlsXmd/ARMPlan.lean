import Proofs.BlsXmd.ARMRange
import Proofs.BlsXmd.ARMIteration
import Proofs.BlsXmd.ARMFields

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

structure Plan (c : Context) where
  msg : ByteArray
  dst : ByteArray
  n : Nat
  work : Region
  uniform : Region
  sp : Address
  domain : HashDomain msg dst
  length : n ≤ maxLength
  window : Window c.sc c.image.fast c.sha sp work
  workspaceFits : workspace msg.size dst.size ≤ work.bytes
  valid : uniform.Valid
  capacity : 24+n ≤ uniform.bytes
  outputHeld : ∀ p, uniform.Contains p → c.sc.exclusive p
  separate : uniform.Disjoint work
  outputStack : uniform.Disjoint (stackRegion sp 416)
  saves : (⟨sp,96⟩ : Region).Valid
  saveWork : (⟨sp,96⟩ : Region).Disjoint work
  saveOutput : (⟨sp,96⟩ : Region).Disjoint uniform
  saveStack : (⟨sp,96⟩ : Region).Disjoint (stackRegion sp 416)

variable {c : Context} (p : Plan c)

def Plan.seed (p : Plan c) := sha (seedInput p.msg p.dst p.n)
def Plan.suffix (p : Plan c) := tagged p.dst
def Plan.pre (p : Plan c) := preimage p.seed p.suffix
def Plan.bytes (p : Plan c) := emitted p.seed p.suffix p.n
def Plan.buf (p : Plan c) := addr p.work.base 8
def Plan.data (p : Plan c) := addr p.work.base 368
def Plan.out (p : Plan c) := addr p.uniform.base 24
def Plan.save (p : Plan c) : Region := ⟨p.sp,96⟩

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
  stack : s.sp = p.sp
  live : s.status = .Running
  len : s.readReg64 .x21 = BitVec.ofNat 64 p.n
  work : s.readReg64 .x22 = p.buf
  output : s.readReg64 .x23 = p.out
  data : s.readReg64 .x26 = p.data
  rights : Access c.sc s.mem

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

end Crypto.BlsXmd.ARM64
