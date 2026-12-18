import Proofs.BlsExpandMessageXmd.RISCVPath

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

def outerRegion (c : Context) : Region := ⟨target c,byteLength outerInstructions+2⟩

def slots (s : CPU) : Region := ⟨(s.reg 2#5)-112#64,112⟩
def nested (s : CPU) := (s.reg 2#5)-112#64-112#64
def inner (s : CPU) : Region := ⟨nested s,112⟩
def bottom (s : CPU) := stackRegion (nested s) 480

structure Source (c : Context) (s : CPU) (base : Addr) where
  value : ByteList
  extent : Nat
  valid : (⟨base,extent⟩ : Region).Valid
  aligned : base.toNat % 8 = 0
  layout : value.WellFormed
  bounded : value.size < 2^64
  accessible : value.size ≤ extent
  encoded : EncodedByteList s.mem base value
  held : ∀ q, (⟨base,extent⟩ : Region).Contains q → c.sc.shared q

def Source.region {base : Addr} (x : Source c s base) : Region := ⟨base,x.extent⟩

structure Buffer (c : Context) (s : CPU) (base : Addr) where
  extent : Nat
  valid : (⟨base,extent⟩ : Region).Valid
  aligned : base.toNat % 8 = 0
  header : 8 ≤ extent
  size : (s.mem.read64 base).toNat = extent
  held : ∀ q, (⟨base,extent⟩ : Region).Contains q → c.sc.exclusive q

def Buffer.region {base : Addr} (x : Buffer c s base) : Region := ⟨base,x.extent⟩

structure Request (c : Context) (s : CPU) where
  pc : s.pc = target c
  link : (s.reg 1#5).toNat % 2 = 0
  message : Source c s (s.reg 10#5)
  tag : Source c s (s.reg 11#5)
  scratch : Buffer c s (s.reg 13#5)
  uniform : Buffer c s (s.reg 14#5)
  lengthValid : (lengthRegion s).Valid
  lengthAligned : (s.reg 12#5).toNat % 8 = 0
  lengthHeld : ∀ q, (lengthRegion s).Contains q → c.sc.shared q
  stackFits : 704 ≤ (s.reg 2#5).toNat
  slotsValid : (slots s).Valid
  slotsHeld : ∀ q, (slots s).Contains q → c.sc.exclusive q
  innerValid : (inner s).Valid
  innerHeld : ∀ q, (inner s).Contains q → c.sc.exclusive q
  rights : Rights c.sc s.mem
  window : Window c (nested s) scratch.region
  disjoint : uniform.region.Disjoint scratch.region
  outStack : uniform.region.Disjoint (bottom s)
  innerWork : (inner s).Disjoint scratch.region
  innerOutput : (inner s).Disjoint uniform.region
  innerStack : (inner s).Disjoint (bottom s)
  ownWork : (slots s).Disjoint scratch.region
  ownOutput : (slots s).Disjoint uniform.region
  ownStack : (slots s).Disjoint (bottom s)
  ownInner : (slots s).Disjoint (inner s)
  literalAligned : (domainRegion c).base.toNat % 8 = 0
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ q, (domainRegion c).Contains q → c.sc.shared q
  literal : Holds s.mem (domainRegion c).base oversizeDstPrefix
  apart : ∀ q, c.sc.shared q → ¬c.sc.exclusive q
  shared : ∀ q, c.sc.shared q → message.region.Contains q ∨ tag.region.Contains q ∨
    (lengthRegion s).Contains q ∨ (domainRegion c).Contains q ∨
    (programRegion c).Contains q ∨ (callerImage c.sha).Contains q ∨
    (outerRegion c).Contains q
  exclusive : ∀ q, c.sc.exclusive q → scratch.region.Contains q ∨ uniform.region.Contains q ∨
    (slots s).Contains q ∨ (inner s).Contains q ∨ (bottom s).Contains q
  domain : (len s).toNat ≤ maxLength →
    required message.value.bytes.size tag.value.bytes.size ≤ scratch.extent →
    24+(len s).toNat ≤ uniform.extent → HashDomain message.value.bytes tag.value.bytes

variable (r : Request c s)

theorem Source.count {base : Addr} (x : Source c s base) :
    (s.mem.read64 (base+16#64)).toNat = x.value.bytes.size := by
  obtain ⟨_,_,_,bound⟩ := x.layout
  have hi := x.bounded
  rw [x.encoded.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Request.enough :
    route s = .expand ↔ (len s).toNat ≤ maxLength ∧
      required r.message.value.bytes.size r.tag.value.bytes.size ≤ r.scratch.extent ∧
      24+(len s).toNat ≤ r.uniform.extent := by
  rw [route_success,msg,dst,work,outSize,r.message.count,r.tag.count,r.scratch.size,r.uniform.size]

def Request.plan (ok : route s = .expand) : Plan c :=
  let facts := r.enough.mp ok
  let size := workspace_required r.message.value.bytes.size r.tag.value.bytes.size
  ⟨r.message.value.bytes,r.tag.value.bytes,(len s).toNat,r.scratch.region,r.uniform.region,
    nested s,r.domain facts.1 facts.2.1 facts.2.2,facts.1,r.window,
    size.1.trans (size.2.trans facts.2.1),r.uniform.aligned,r.uniform.valid,facts.2.2,r.uniform.held,r.disjoint,
    r.outStack,r.innerValid,r.innerWork,r.innerOutput,r.innerStack⟩

include r in
theorem Request.separate {a b : Region} (ha : ∀ q, a.Contains q → c.sc.shared q)
    (hb : ∀ q, b.Contains q → c.sc.exclusive q) : a.Disjoint b :=
  fun q hits => r.apart q (ha q hits.1) (hb q hits.2)

def Request.input (ok : route s = .expand) {base : Addr} (x : Source c s base) :
    Input (r.plan ok) x.value.bytes :=
  ⟨x.region,x.value.offset,x.value.size,x.layout,x.accessible,x.valid,x.aligned,x.held,
    r.separate x.held r.scratch.held,r.separate x.held r.uniform.held,r.separate x.held r.innerHeld,
    r.separate x.held r.window.stackHeld⟩

/-- No message payload, DST payload or scratch contents are present. -/
structure Public (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : (s.reg 2#5) = (t.reg 2#5)
  p0 : s.reg 10#5 = t.reg 10#5
  p1 : s.reg 11#5 = t.reg 11#5
  p2 : s.reg 12#5 = t.reg 12#5
  p3 : s.reg 13#5 = t.reg 13#5
  p4 : s.reg 14#5 = t.reg 14#5
  msgEq : msg s = msg t
  dstEq : dst s = dst t
  lenEq : len s = len t
  workEq : work s = work t
  outputEq : outSize s = outSize t



theorem Public.route_eq (same : Public s t) : route s = route t := by
  rw [route,route,same.msgEq,same.dstEq,same.lenEq,same.workEq,same.outputEq]

structure SameRequest (r : Request c s) (k : Request d t) : Prop where
  image : c.image = d.image
  base : c.base = d.base
  headers : Public s t
  link : s.reg 11#5 = t.reg 11#5
  msgRegion : r.message.region = k.message.region
  msgOffset : r.message.value.offset = k.message.value.offset
  dstRegion : r.tag.region = k.tag.region
  dstOffset : r.tag.value.offset = k.tag.value.offset

#print axioms Source.count
#print axioms Request.enough
#print axioms Request.separate
#print axioms Public.route_eq

end Crypto.BlsExpandMessageXmd.RISCV64
