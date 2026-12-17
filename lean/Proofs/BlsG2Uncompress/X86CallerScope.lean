import Proofs.BlsG2Uncompress.X86BodyPair
import Proofs.BlsG1Uncompress.X86CompleteFamily

set_option maxRecDepth 25000
set_option maxHeartbeats 930000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants wrapper_replay_image)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable {wa wb : Authority}

variable {hi lo : FieldElement}

open Crypto.HMACSHA256.X86_64 (savedBase)
variable {ca cb : Authority}

open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG1Uncompress.X86_64 (schedule_on_caller)

abbrev callerInput (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
abbrev callerOutput (s : Cpu) : Region := pointRegion (s.regs.get .rsi)
abbrev callerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
abbrev callerFrame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1728#64, 1728⟩
abbrev saveArea (s : Cpu) : Region := ⟨savedBase s, 48⟩

def linkedRegion (fast : Bool) (base : Val) (i : CompletedImage fast) : Region :=
  let family := completedFamily fast base
  ⟨family.address i, byteLength (family.bytes i)⟩

/-- The square-root call also checks the loaded padding after its final return. -/
def linkedCode (fast : Bool) (base p : Val) : Prop :=
  (∃ i, (linkedRegion fast base i).Contains p) ∨
    (@BlsFp2Sqrt.X86_64.codeArea ⟨fast⟩ (CallSite.sqrt.target fast base) .wrapper).Contains p

def parserConstants (fast : Bool) (base p : Val) : Prop :=
  let addr := parserAddress fast base
  if fast then
    (BlsFpFromBytes.StandardADXX86_64.radixRegion addr).Contains p ∨
    (BlsFpFromBytes.StandardADXX86_64.parserRegion addr).Contains p ∨
    (BlsFpFromBytes.StandardADXX86_64.constantsRegion addr).Contains p
  else
    (BlsFpFromBytes.StandardX86_64.radixRegion addr).Contains p ∨
    (BlsFpFromBytes.StandardX86_64.parserRegion addr).Contains p ∨
    (BlsFpFromBytes.StandardX86_64.constantsRegion addr).Contains p

def signConstants (fast : Bool) (base p : Val) : Prop :=
  let addr := CallSite.sign.target fast base
  if fast then
    (BlsFp2SignBit.X86_64.ADX.constantPool addr).Contains p ∨
    (BlsFp2SignBit.X86_64.ADX.childPool addr).Contains p
  else
    (BlsFp2SignBit.X86_64.StandardCall.constantPool addr).Contains p ∨
    (BlsFp2SignBit.X86_64.StandardCall.childPool addr).Contains p

def linkedLiteral (fast : Bool) (base : Val) (s : Cpu) (p : Val) : Prop :=
  (Region.mk (oneAddress base) 48).Contains p ∨
  (Region.mk (base + BitVec.ofNat 64 x86TwistDelta) 96).Contains p ∨
  parserConstants fast base p ∨
  (∃ op, (BlsFp2SquareStandard.X86_64.poolRegion fast (callSlots fast base .square s) op).Contains p) ∨
  (∃ op, (BlsFp2MulStandard.X86_64.poolRegion fast (callSlots fast base .cube s) op).Contains p) ∨
  (BlsFp2AddStandard.X86_64.pool fast (CallSite.add.target fast base)).Contains p ∨
  (@BlsFp2Sqrt.X86_64.constants ⟨fast⟩ (CallSite.sqrt.target fast base) p) ∨
  signConstants fast base p ∨
  (BlsFp2NegStandard.X86_64.modulusTable (callSlots fast base .negate s)).Contains p

def callerScope (fast : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (callerInput s).Contains p ∨ (callerLink s).Contains p ∨
    linkedCode fast base p ∨ linkedLiteral fast base s p
  exclusive p := (callerFrame s).Contains p ∨ (callerOutput s).Contains p

def callerAuthority (fast : Bool) (base : Val) (s : Cpu) (outer : Authority) :=
  parserAuthority outer (callerScope fast base s) (linkedCode fast base)

def bodyAuthority (s : Cpu) (publish : Bool) (outer : Authority) : Authority :=
  { outer with writable := fun p => outer.writable p ∧ ¬(saveArea s).Contains p ∧
      (publish = true ∨ ¬(callerOutput s).Contains p) }

theorem body_subset (s : Cpu) (publish : Bool) (outer : Authority) :
    Subset (bodyAuthority s publish outer) outer :=
  ⟨fun _ h => h, fun _ h => h.1, fun _ h => h⟩

/-- Entry placements depend only on the three public pointers and the shared
    input, return slot, images and literals. No internal stack contents are assumed. -/
structure LayoutView (fast : Bool) (base : Val) (s v : Cpu) : Prop where
  stack : v.regs.get .rsp = s.regs.get .rsp - 456#64
  input : v.regs.get .rbx = s.regs.get .rdi
  output : v.regs.get .rbp = s.regs.get .rsi
  shared : ∀ p, (callerScope fast base s).shared p → v.mem.read p = s.mem.read p

structure CallerResources (fast : Bool) (base : Val) (outer : Authority) (s : Cpu) : Prop where
  start : Start fast base (callerAuthority fast base s outer) s
  stackAvailable : 1728 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  inputAligned : (callerInput s).base.toNat % 8 = 0
  outputAligned : (callerOutput s).base.toNat % 8 = 0
  inputValid : (callerInput s).Valid
  outputValid : (callerOutput s).Valid
  linkValid : (callerLink s).Valid
  codeValid : ∀ i, (linkedRegion fast base i).Valid
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded ((completedFamily fast base).bytes i)
    ((completedFamily fast base).address i) s
  stackOutput : (callerFrame s).Disjoint (callerOutput s)
  separate : ∀ p, (callerScope fast base s).exclusive p → ¬(callerScope fast base s).shared p
  invalid : X86.canonical (base + 0x5c3#64) = true
  finite : X86.canonical (base + 0x1b6#64) = true
  placement : ∀ v, LayoutView fast base s v →
    BodyRoom fast base (bodyAuthority s false (callerAuthority fast base s outer))
      (bodyAuthority s true (callerAuthority fast base s outer)) v

theorem CallerResources.saved (c : CallerResources fast base ca s) :
    (saveArea s).Valid ∧ ∀ p, (saveArea s).Contains p → (callerFrame s).Contains p := by
  have low := c.stackAvailable
  have sub : (s.regs.get .rsp - 1728#64).toNat = (s.regs.get .rsp).toNat - 1728 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact low)
  have off : (savedBase s).toNat = (s.regs.get .rsp).toNat - 48 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ (s.regs.get .rsp).toNat; omega)
  constructor
  · change (savedBase s).toNat + 48 ≤ 2^64
    have := (s.regs.get .rsp).isLt
    omega
  · intro p hit
    simp only [Region.Contains, off, sub] at hit ⊢
    omega

theorem Started.outside (h : Started fast base s v) (c : CallerResources fast base ca s)
    (p : Val) (apart : ¬(callerFrame s).Contains p) : v.mem.read p = s.mem.read p := by
  rw [h.memory, ← (capture_effect s c.start.live).memory]
  exact capture_frame_byte s c.start.live p
    (caller_outside_delta _ c.saved.1 p (fun hit => apart (c.saved.2 p hit)))

theorem Started.view (h : Started fast base s v) (c : CallerResources fast base ca s) :
    LayoutView fast base s v :=
  ⟨h.stack, h.input, h.output, fun p shared => h.outside c p (fun hit => c.separate p (.inl hit) shared)⟩

#print axioms body_subset
#print axioms CallerResources.saved
#print axioms Started.outside
#print axioms Started.view

end Crypto.BlsG2Uncompress.X86_64
