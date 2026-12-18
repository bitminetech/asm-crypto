import Proofs.BlsXmd.X86HashReturn
import Proofs.BlsXmd.X86Copy
import Proofs.BlsXmd.Stream

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

structure Plan (c : Context) where
  msg : ByteArray
  dst : ByteArray
  n : Nat
  work : Region
  uniform : Region
  sp : Val
  domain : HashDomain msg dst
  length : n ≤ maxLength
  window : Window c sp work
  workspaceFits : workspace msg.size dst.size ≤ work.bytes
  aligned : uniform.base.toNat % 8 = 0
  valid : uniform.Valid
  capacity : 24+n ≤ uniform.bytes
  outputHeld : ∀ p, uniform.Contains p → c.sc.exclusive p
  separate : uniform.Disjoint work
  outputStack : uniform.Disjoint (stackRegion sp 512)
  slotHeld : ∀ q, (⟨sp,24⟩ : Region).Contains q → c.sc.exclusive q
  saves : (⟨sp,80⟩ : Region).Valid
  saveWork : (⟨sp,80⟩ : Region).Disjoint work
  saveOutput : (⟨sp,80⟩ : Region).Disjoint uniform
  saveStack : (⟨sp,80⟩ : Region).Disjoint (stackRegion sp 512)

variable {c : Context} (p : Plan c)

def Plan.seed (p : Plan c) := sha (seedInput p.msg p.dst p.n)
def Plan.suffix (p : Plan c) := tagged p.dst
def Plan.pre (p : Plan c) := preimage p.seed p.suffix
def Plan.bytes (p : Plan c) := emitted p.seed p.suffix p.n
def Plan.buf (p : Plan c) := addr p.work.base 8
def Plan.data (p : Plan c) := addr p.work.base 368
def Plan.out (p : Plan c) := addr p.uniform.base 24
def Plan.save (p : Plan c) : Region := ⟨p.sp,80⟩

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


structure Stable (p : Plan c) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = p.sp
  len : s.regs.get .r12 = BitVec.ofNat 64 p.n
  work : s.regs.get .r13 = p.buf
  output : s.regs.get .r14 = p.out
  direction : s.flags.df = false

def Tagged (p : Plan c) (s : Cpu) := s.regs.get .rbp = BitVec.ofNat 64 p.suffix.size

structure Material (p : Plan c) (m : Arm64.Memory) : Prop where
  seed : Holds m (addr p.work.base 8) p.seed
  suffix : Holds m (addr p.work.base 72) p.suffix

structure Published (p : Plan c) (m : Arm64.Memory) (i : Nat) : Prop where
  size : m.read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  offset : m.read64 (p.uniform.base+8) = 24#64
  count : m.read64 (p.uniform.base+16) = BitVec.ofNat 64 p.n
  bytes : Holds m p.out (p.bytes i)

variable {p} {m m' : Arm64.Memory} {i n : Nat}

theorem Material.same (h : Material p m) (keep : Same m m' p.work) : Material p m' := by
  have valid := p.window.valid
  have space := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  exact ⟨keep.bytes valid h.seed (by omega),keep.bytes valid h.suffix (by omega)⟩

theorem Material.store (h : Material p m)
    (w : Writes m m' (addr p.work.base off) n) (fits : off+n ≤ p.work.bytes)
    (sep : 344 ≤ off ∨ (40 ≤ off ∧ off+n ≤ 72)) : Material p m' := by
  have small : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have space := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  exact ⟨w.away h.seed (by omega) (by omega) (by omega),
    w.away h.suffix (by omega) (by omega) (by omega)⟩

theorem Published.same (h : Published p m i) (keep : Same m m' p.uniform) :
    Published p m' i := by
  have fits := p.capacity
  have sz := p.emitted_size i
  have bound : written p.n i ≤ p.n := Nat.min_le_left _ _
  have words := keep.word p.valid
  have first := words 0 (by omega)
  simp [addr] at first
  exact ⟨first.trans h.size,(words 8 (by omega)).trans h.offset,(words 16 (by omega)).trans h.count,
    keep.bytes (i := 24) p.valid h.bytes (by omega)⟩

theorem Published.store (h : Published p m i)
    (w : Writes m m' (addr p.work.base off) n) (fits : off+n ≤ p.work.bytes) :
    Published p m' i := h.same (w.apart p.window.valid fits p.separate)

theorem Stable.hash (h : Stable p s) (run : Called c p.sp p.work s t site a ev)
    (path : Path c s ev t) : Stable p t :=
  ⟨run.stack,(run.kept 2).trans h.len,(run.kept 3).trans h.work,
    (run.kept 4).trans h.output,path.df.trans h.direction⟩

theorem Tagged.hash (h : Tagged p s) (run : Called c p.sp p.work s t site a ev) : Tagged p t :=
  (run.kept 1).trans h

theorem Published.hash (h : Published p (byteView s.mem) i)
    (run : Called c p.sp p.work s t site a ev) : Published p (byteView t.mem) i :=
  h.same (run.apart p.outputStack p.separate)

theorem Material.block (prev : Material p (byteView s.mem))
    (run : Called c p.sp p.work s t .block a ev) : Material p (byteView t.mem) := by
  have cap := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  have valid := p.window.valid
  refine ⟨prev.seed.slice valid (by omega) (run.beforeHeader (by omega) ?_),
    prev.suffix.slice valid (by omega) (run.beforeHeader (by omega) ?_)⟩
  all_goals simp only [HashSite.outOff];omega

theorem Plan.buf_plus (p : Plan c) (i : Nat) :
    p.buf + BitVec.ofNat 64 i = addr p.work.base (8 + i) := addr_add _ _ _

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
#print axioms Stable.hash
#print axioms Tagged.hash
#print axioms Published.hash
#print axioms Material.block
#print axioms Plan.buf_plus

end Crypto.BlsXmd.X86_64
