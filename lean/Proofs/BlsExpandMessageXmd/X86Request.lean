import Proofs.BlsExpandMessageXmd.X86Gate

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsExpandMessageXmd.X86_64

open Crypto.BlsXmd hiding Path
open Crypto.BlsXmd.X86_64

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

variable {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)


open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Val}

def outerRegion (c : Context) : Region := ⟨target c,118⟩

def slots (s : Cpu) := regionSlice (savedRegion s) 0 48
def stack (s : Cpu) := callerStack s 8#64
def nested (s : Cpu) := stack s - 80#64
def inner (s : Cpu) : Region := ⟨nested s,80⟩
def bottom (s : Cpu) := stackRegion (nested s) 512

structure Source (c : Context) (s : Cpu) (base : Val) where
  value : ByteList
  extent : Nat
  valid : (⟨base,extent⟩ : Region).Valid
  aligned : base.toNat % 8 = 0
  layout : value.WellFormed
  bounded : value.size < 2^64
  accessible : value.size ≤ extent
  encoded : EncodedByteList (byteView s.mem) base value
  held : ∀ q, (⟨base,extent⟩ : Region).Contains q → c.sc.shared q

def Source.region {base : Val} (x : Source c s base) : Region := ⟨base,x.extent⟩

structure Buffer (c : Context) (s : Cpu) (base : Val) where
  extent : Nat
  valid : (⟨base,extent⟩ : Region).Valid
  aligned : base.toNat % 8 = 0
  header : 8 ≤ extent
  size : (s.mem.readSize .q base).toNat = extent
  held : ∀ q, (⟨base,extent⟩ : Region).Contains q → c.sc.exclusive q

def Buffer.region {base : Val} (x : Buffer c s base) : Region := ⟨base,x.extent⟩

structure Request (c : Context) (s : Cpu) where
  pc : s.rip = target c
  live : s.ms = none
  direction : s.flags.df = false
  stackAuth : Stack c s
  linkHeld : ∀ q, (linkage s).Contains q → c.sc.shared q
  message : Source c s (s.regs.get .rdi)
  tag : Source c s (s.regs.get .rsi)
  scratch : Buffer c s (s.regs.get .rcx)
  uniform : Buffer c s (s.regs.get .r8)
  lengthValid : (lengthRegion s).Valid
  lengthAligned : (s.regs.get .rdx).toNat % 8 = 0
  lengthHeld : ∀ q, (lengthRegion s).Contains q → c.sc.shared q
  stackFits : 648 ≤ (s.regs.get .rsp).toNat
  innerValid : (inner s).Valid
  innerHeld : ∀ q, (inner s).Contains q → c.sc.exclusive q
  window : Window c (nested s) scratch.region
  disjoint : uniform.region.Disjoint scratch.region
  outStack : uniform.region.Disjoint (bottom s)
  innerWork : (inner s).Disjoint scratch.region
  innerOutput : (inner s).Disjoint uniform.region
  innerStack : (inner s).Disjoint (bottom s)
  ownWork : (savedRegion s).Disjoint scratch.region
  ownOutput : (savedRegion s).Disjoint uniform.region
  ownStack : (savedRegion s).Disjoint (bottom s)
  ownInner : (savedRegion s).Disjoint (inner s)
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ q, (domainRegion c).Contains q → c.sc.shared q
  literal : Holds (byteView s.mem) (domainRegion c).base oversizeDstPrefix
  apart : ∀ q, c.sc.shared q → ¬c.sc.exclusive q
  shared : ∀ q, c.sc.shared q → message.region.Contains q ∨ tag.region.Contains q ∨
    (lengthRegion s).Contains q ∨ (domainRegion c).Contains q ∨
    (programRegion c).Contains q ∨ c.hashRegion.Contains q ∨ (linkage s).Contains q ∨
    (outerRegion c).Contains q
  exclusive : ∀ q, c.sc.exclusive q → scratch.region.Contains q ∨ uniform.region.Contains q ∨
    (slots s).Contains q ∨ (inner s).Contains q ∨ (bottom s).Contains q
  domain : (len s).toNat ≤ maxLength →
    required message.value.bytes.size tag.value.bytes.size ≤ scratch.extent →
    24+(len s).toNat ≤ uniform.extent → HashDomain message.value.bytes tag.value.bytes

variable (r : Request c s)

theorem Source.count {base : Val} (x : Source c s base) :
    (s.mem.readSize .q (base+16#64)).toNat = x.value.bytes.size := by
  obtain ⟨_,_,_,bound⟩ := x.layout
  have hi := x.bounded
  rw [byteView_read64,x.encoded.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Request.enough :
    route s = .expand ↔ (len s).toNat ≤ maxLength ∧
      required r.message.value.bytes.size r.tag.value.bytes.size ≤ r.scratch.extent ∧
      24+(len s).toNat ≤ r.uniform.extent := by
  rw [route_success,msg,dst,work,outSize,r.message.count,r.tag.count,r.scratch.size,r.uniform.size]

include r in
theorem Request.slotsValid : (slots s).Valid :=
  regionSlice_valid _ _ _ r.stackAuth.valid (by change 0+48 ≤ 56;decide)

def Request.plan (ok : route s = .expand) : Plan c :=
  let facts := r.enough.mp ok
  let size := workspace_required r.message.value.bytes.size r.tag.value.bytes.size
  ⟨r.message.value.bytes,r.tag.value.bytes,(len s).toNat,r.scratch.region,r.uniform.region,
    nested s,r.domain facts.1 facts.2.1 facts.2.2,facts.1,r.window,
    size.1.trans (size.2.trans facts.2.1),r.uniform.aligned,r.uniform.valid,facts.2.2,r.uniform.held,r.disjoint,
    r.outStack,fun q h => r.innerHeld q ⟨h.1,Nat.lt_of_lt_of_le h.2 (by
      change (nested s).toNat+24 ≤ (nested s).toNat+80
      omega)⟩,r.innerValid,r.innerWork,r.innerOutput,r.innerStack⟩

include r in
theorem Request.separate {a b : Region} (ha : ∀ q, a.Contains q → c.sc.shared q)
    (hb : ∀ q, b.Contains q → c.sc.exclusive q) : a.Disjoint b :=
  fun q hits => r.apart q (ha q hits.1) (hb q hits.2)

def Request.input (ok : route s = .expand) {base : Val} (x : Source c s base) :
    Input (r.plan ok) x.value.bytes :=
  ⟨x.region,x.value.offset,x.value.size,x.layout,x.accessible,x.valid,x.aligned,x.held,
    r.separate x.held r.scratch.held,r.separate x.held r.uniform.held,r.separate x.held r.innerHeld,
    r.separate x.held r.window.stackHeld⟩

/-- No message payload, DST payload or scratch contents are present. -/
structure Public (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : (s.regs.get .rsp) = (t.regs.get .rsp)
  p0 : s.regs.get .rdi = t.regs.get .rdi
  p1 : s.regs.get .rsi = t.regs.get .rsi
  p2 : s.regs.get .rdx = t.regs.get .rdx
  p3 : s.regs.get .rcx = t.regs.get .rcx
  p4 : s.regs.get .r8 = t.regs.get .r8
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
  link : link s = link t
  msgRegion : r.message.region = k.message.region
  msgOffset : r.message.value.offset = k.message.value.offset
  dstRegion : r.tag.region = k.tag.region
  dstOffset : r.tag.value.offset = k.tag.value.offset

#print axioms Source.count
#print axioms Request.enough
#print axioms Request.slotsValid
#print axioms Request.separate
#print axioms Public.route_eq

end Crypto.BlsExpandMessageXmd.X86_64
