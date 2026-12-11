import Proofs.Ed25519PointMul.X86NativePath
import Proofs.Ed25519PointMul.Reference

namespace Crypto.Ed25519.PointMul.X86_64
set_option maxRecDepth 8192

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)

def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 1160#64, 1160⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def scalarRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 128⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 128⟩
def coefficientRegion (base : Val) : Region := PointAdd.X86_64.coefficientRegion (addBase base)

def shared (base : Val) (s : Cpu) (p : Val) : Prop :=
  textFootprint base p ∨ (coefficientRegion base).Contains p ∨ (returnRegion s).Contains p ∨
    (scalarRegion s).Contains p ∨ (inputRegion s).Contains p

def borrow (base : Val) (s : Cpu) : BorrowScope :=
  ⟨shared base s, fun p => (stackRegion s).Contains p ∨ (outputRegion s).Contains p⟩

def scalarAt (s : Cpu) (p : Val) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read (p + BitVec.ofNat 64 i.val))

def Executable (bytes : List (Array UInt8)) (base : Val) (auth : Authority) : Prop :=
  ∀ i < byteLength bytes, canonical (base + BitVec.ofNat 64 i) = true ∧
    auth.executable (base + BitVec.ofNat 64 i)

structure TextLoaded (base : Val) (s : Cpu) : Prop where
  wrapper : loaded pointMulImage base s
  add : loaded PointAdd.X86_64.instructions (addBase base) s
  double : loaded PointDouble.X86_64.instructions (doubleBase base) s
  addField : ∀ op, loaded (PointAdd.X86_64.childBytes op) (PointAdd.X86_64.childBase (addBase base) op) s
  doubleField : ∀ op, loaded (PointDouble.X86_64.childBytes op) (PointDouble.X86_64.childBase (doubleBase base) op) s

structure Call (base : Val) where
  cpu : Cpu
  auth : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  text : TextLoaded base cpu
  exec : ∀ p, textFootprint base p → auth.executable p
  wrapperFits : (⟨base, byteLength pointMulImage⟩ : Region).Valid
  addFits : (PointAdd.X86_64.wrapperRegion (addBase base)).Valid
  doubleFits : (PointDouble.X86_64.wrapperRegion (doubleBase base)).Valid
  addFieldFits : ∀ op, (PointAdd.X86_64.childRegion (addBase base) op).Valid
  doubleFieldFits : ∀ op, (PointDouble.X86_64.childRegion (doubleBase base) op).Valid
  coefficientFits : (coefficientRegion base).Valid
  inputFits : (inputRegion cpu).Valid
  scalarFits : (scalarRegion cpu).Valid
  outputFits : (outputRegion cpu).Valid
  returnFits : (returnRegion cpu).Valid
  stackFits : 1160 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  addAligned : (addBase base).toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  addresses : ∀ p, (borrow base cpu).protected p → canonical p = true
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackRead : ∀ p, (stackRegion cpu).Contains p → auth.readable p
  stackWrite : ∀ p, (stackRegion cpu).Contains p → auth.writable p
  returnRead : ∀ p, (returnRegion cpu).Contains p → auth.readable p
  inputRead : ∀ p, (inputRegion cpu).Contains p → auth.readable p
  scalarRead : ∀ p, (scalarRegion cpu).Contains p → auth.readable p
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → auth.readable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → auth.writable p
  inputValid : WellFormed (pointAt cpu (inputRegion cpu).base)
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      PointAdd.X86_64.coefficientBytes[i.val]!

def Call.borrowed {base : Val} (c : Call base) : Authority where
  readable p := c.auth.readable p ∧ (borrow base c.cpu).protected p
  writable p := c.auth.writable p ∧ (borrow base c.cpu).exclusive p
  executable p := c.auth.executable p ∧ textFootprint base p

theorem Call.scoped {base : Val} (c : Call base) : ScopedAuthority (borrow base c.cpu) c.borrowed :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

theorem Call.sharedNotWritable {base : Val} (c : Call base) {p : Val}
    (shared : shared base c.cpu p) : ¬c.borrowed.writable p := by
  intro h
  exact h.2.elim (fun stack => c.stackShared p stack shared) (fun out => c.outputShared p out shared)

theorem Call.codeAuthority {base : Val} (c : Call base) {bytes : List (Array UInt8)} {addr : Val}
    (text : ∀ i < byteLength bytes, textFootprint base (addr + BitVec.ofNat 64 i)) :
    CodeAuthority bytes addr c.borrowed :=
  ⟨fun i h => ⟨c.addresses _ (.inl (.inl (text i h))), c.exec _ (text i h), text i h⟩,
    fun _ h => c.sharedNotWritable (.inl h.2)⟩

theorem Call.stackValid {base : Val} (c : Call base) : (stackRegion c.cpu).Valid := by
  have fits : 1160#64 ≤ c.cpu.regs.get .rsp := c.stackFits
  change (c.cpu.regs.get .rsp - 1160#64).toNat + 1160 ≤ 2^64
  rw [BitVec.toNat_sub_of_le fits]
  have cap := (c.cpu.regs.get .rsp).isLt
  have floor := c.stackFits
  change (c.cpu.regs.get .rsp).toNat - 1160 + 1160 ≤ 2^64
  omega

theorem Call.stackOffset {base : Val} (c : Call base) (i : Nat) (bound : i < 1160) :
    (stackRegion c.cpu).Contains ((stackRegion c.cpu).base + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ c.stackValid i bound

theorem Call.wrapperCode {base : Val} (c : Call base) : CodeAuthority pointMulImage base c.borrowed :=
  c.codeAuthority fun i h => .inl ⟨i, h, rfl⟩

theorem Call.keepsText {base : Val} (c : Call base) {s out : Cpu} {events : List Event}
    (path : NativePath base c.borrowed s events out) (before : TextLoaded base s) :
    TextLoaded base out :=
  ⟨path.keepsLoaded c.wrapperCode before.wrapper,
    path.keepsLoaded (c.codeAuthority fun i h => .inr (.inl ⟨i, h, rfl⟩)) before.add,
    path.keepsLoaded (c.codeAuthority fun i h => .inr (.inr (.inl ⟨i, h, rfl⟩))) before.double,
    fun op => path.keepsLoaded (c.codeAuthority fun i h => .inr (.inr (.inr (.inl ⟨op, i, h, rfl⟩))))
      (before.addField op),
    fun op => path.keepsLoaded (c.codeAuthority fun i h => .inr (.inr (.inr (.inr ⟨op, i, h, rfl⟩))))
      (before.doubleField op)⟩

theorem entryFromCall {base : Val} (c : Call base) : PointMulEntryProof base c.borrowed c.cpu := by
  apply pointMulEntry_fromMemory
  refine ⟨c.text.wrapper, c.wrapperCode, c.entry, c.live, ?_, ?_⟩
  · intro j bound
    have address : callerStack c.cpu 392#64 + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (720 + j) := by
      unfold callerStack stackRegion
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [address]
    have h := c.stackOffset (720+j) (by omega)
    exact ⟨c.addresses _ (.inr (.inl h)), c.stackWrite _ h, .inl h⟩
  · intro j bound
    have h := caller_region_contains_offset _ c.inputFits j bound
    exact ⟨c.addresses _ (.inl (.inr (.inr (.inr (.inr h))))),
      c.inputRead _ h, .inl (.inr (.inr (.inr (.inr h))))⟩

end Crypto.Ed25519.PointMul.X86_64
