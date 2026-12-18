import Proofs.BlsExpandMessageXmd.ARMCall

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.Baseline hiding Address
open Crypto.BlsXmd.ARM64 (Context Plan Part Input Stack Saved Plain ProfileABI ReadyCode Code
  Access Writes Same Holds Enter WorkerPost WorkerTrace WorkerPublic Return Schedule
  lengthRegion domainRegion programRegion vector_registers hashText Window)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents restoreState savedRegister
  writeWords_canRead writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.HMACSHA256 (stackRegion EncodedByteList BorrowedNative)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Kzg.FrPow.ARM64 (modelStep modelEnvironment)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {c : Context} {s t u : State} {log : List InstructionObservation}

def slots (s : State) : Region := ⟨s.sp-96#64,96⟩
def nested (s : State) := s.sp-96#64-96#64
def inner (s : State) : Region := ⟨nested s,96⟩
def bottom (s : State) := stackRegion (nested s) 416

structure Source (c : Context) (s : State) (base : Address) where
  value : ByteList
  extent : Nat
  valid : (⟨base,extent⟩ : Region).Valid
  aligned : base.toNat % 8 = 0
  layout : value.WellFormed
  bounded : value.size < 2^64
  accessible : value.size ≤ extent
  encoded : EncodedByteList s.mem base value
  held : ∀ q, (⟨base,extent⟩ : Region).Contains q → c.sc.shared q

def Source.region {base : Address} (x : Source c s base) : Region := ⟨base,x.extent⟩

structure Buffer (c : Context) (s : State) (base : Address) where
  extent : Nat
  valid : (⟨base,extent⟩ : Region).Valid
  aligned : base.toNat % 8 = 0
  header : 8 ≤ extent
  size : (s.mem.read64 base).toNat = extent
  held : ∀ q, (⟨base,extent⟩ : Region).Contains q → c.sc.exclusive q

def Buffer.region {base : Address} (x : Buffer c s base) : Region := ⟨base,x.extent⟩

structure Request (c : Context) (s : State) where
  message : Source c s (s.readReg64 .x0)
  tag : Source c s (s.readReg64 .x1)
  scratch : Buffer c s (s.readReg64 .x3)
  uniform : Buffer c s (s.readReg64 .x4)
  lengthValid : (lengthRegion s).Valid
  lengthAligned : (s.readReg64 .x2).toNat % 8 = 0
  lengthHeld : ∀ q, (lengthRegion s).Contains q → c.sc.shared q
  stackFits : 608 ≤ s.sp.toNat
  slotsValid : (slots s).Valid
  slotsHeld : ∀ q, (slots s).Contains q → c.sc.exclusive q
  innerValid : (inner s).Valid
  innerHeld : ∀ q, (inner s).Contains q → c.sc.exclusive q
  rights : Access c.sc s.mem
  window : Window c.sc c.image.fast c.sha (nested s) scratch.region
  disjoint : uniform.region.Disjoint scratch.region
  outStack : uniform.region.Disjoint (bottom s)
  innerWork : (inner s).Disjoint scratch.region
  innerOutput : (inner s).Disjoint uniform.region
  innerStack : (inner s).Disjoint (bottom s)
  ownWork : (slots s).Disjoint scratch.region
  ownOutput : (slots s).Disjoint uniform.region
  ownStack : (slots s).Disjoint (bottom s)
  ownInner : (slots s).Disjoint (inner s)
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ q, (domainRegion c).Contains q → c.sc.shared q
  literal : Holds s.mem (domainRegion c).base oversizeDstPrefix
  apart : ∀ q, c.sc.shared q → ¬c.sc.exclusive q
  shared : ∀ q, c.sc.shared q → message.region.Contains q ∨ tag.region.Contains q ∨
    (lengthRegion s).Contains q ∨ (domainRegion c).Contains q ∨
    (programRegion (c.code .worker)).Contains q ∨ (hashText c.image.fast c.sha).Contains q ∨
    (programRegion (c.code .wrapper)).Contains q
  exclusive : ∀ q, c.sc.exclusive q → scratch.region.Contains q ∨ uniform.region.Contains q ∨
    (slots s).Contains q ∨ (inner s).Contains q ∨ (bottom s).Contains q
  domain : (len s).toNat ≤ maxLength →
    required message.value.bytes.size tag.value.bytes.size ≤ scratch.extent →
    24+(len s).toNat ≤ uniform.extent → HashDomain message.value.bytes tag.value.bytes

variable (r : Request c s)

theorem Source.count {base : Address} (x : Source c s base) :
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
    size.1.trans (size.2.trans facts.2.1),r.uniform.valid,facts.2.2,r.uniform.held,r.disjoint,
    r.outStack,r.innerValid,r.innerWork,r.innerOutput,r.innerStack⟩

include r in
theorem Request.separate {a b : Region} (ha : ∀ q, a.Contains q → c.sc.shared q)
    (hb : ∀ q, b.Contains q → c.sc.exclusive q) : a.Disjoint b :=
  fun q hits => r.apart q (ha q hits.1) (hb q hits.2)

def Request.input (ok : route s = .expand) {base : Address} (x : Source c s base) :
    Input (r.plan ok) x.value.bytes :=
  ⟨x.region,x.value.offset,x.value.size,x.layout,x.accessible,x.valid,x.held,
    r.separate x.held r.scratch.held,r.separate x.held r.uniform.held,r.separate x.held r.innerHeld,
    r.separate x.held r.window.stackHeld⟩

#print axioms Source.count
#print axioms Request.enough
#print axioms Request.separate

end Crypto.BlsExpandMessageXmd.ARM64
