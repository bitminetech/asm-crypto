import Proofs.BlsFp2SquareStandard.X86Linked
import Proofs.BlsFp2SquareStandard.Storage
import Proofs.BlsFpMul.X86ADXEqual
import Proofs.BlsFpMul.X86StandardEqual

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

def imageRegion (sha : Bool) (s : Cpu) (image : ImageId) : Region :=
  ⟨imageAddress sha s.rip image, byteLength (imageBytes sha image)⟩

def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 312#64, 312⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def poolRegion (sha : Bool) (s : Cpu) : Operation → Region
  | .add => ⟨imageAddress sha s.rip .add + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩
  | .subtract => ⟨imageAddress sha s.rip .sub + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset, 48⟩
  | .multiply => if sha then Crypto.BlsFpMul.X86_64.ADX.poolRegion (imageAddress sha s.rip .adx)
      else Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (imageAddress sha s.rip .mul)

def parameters (sha : Bool) (s : Cpu) : BorrowScope where
  shared p := (∃ image : ImageId, (imageRegion sha s image).Contains p) ∨
    (∃ op : Operation, (poolRegion sha s op).Contains p) ∨ (linkRegion s).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (outputRegion s).Contains p ∨ (stackRegion s).Contains p

structure Placed (sha : Bool) (start curr : Cpu) (a : Authority) : Prop where
  image : ∀ id : ImageId, Crypto.P256.ModAdd.X86_64.loaded (imageBytes sha id) (imageAddress sha start.rip id) curr
  code : ∀ id : ImageId, Crypto.Poly1305.X86_64.CodeAuthority (imageBytes sha id) (imageAddress sha start.rip id) a

abbrev Path (sha : Bool) (s : Cpu) := Crypto.X86_64.Linked.LinkedReplay (family sha s.rip)

theorem Path.keeps_placed {sha : Bool} {start curr out : Cpu} {a : Authority} {events : List Crypto.X86_64.Event}
    (path : Path sha start a curr events out) (loaded : Placed sha start curr a) : Placed sha start out a := by
  refine ⟨fun id => path.keeps_code ⟨(loaded.code id).code, (loaded.code id).separate⟩ (loaded.image id), loaded.code⟩

def readCoefficients (m : Mem) (p : Val) : Coefficients :=
  ⟨readWords (byteView m) p, readWords (byteView m) (p + 48#64)⟩

abbrev CanRead (r : Region) (authority : Authority) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ authority.readable p

abbrev CanWrite (r : Region) (authority : Authority) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ authority.writable p

structure Resources (sha : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ id : ImageId, Crypto.P256.ModAdd.X86_64.loaded (imageBytes sha id) (imageAddress sha cpu.rip id) cpu
  executeCode : ∀ id : ImageId, ∀ j < byteLength (imageBytes sha id),
    canonical (imageAddress sha cpu.rip id + BitVec.ofNat 64 j) = true ∧ authority.executable (imageAddress sha cpu.rip id + BitVec.ofNat 64 j)
  codeValid : ∀ image : ImageId, (imageRegion sha cpu image).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  stackValid : (stackRegion cpu).Valid
  linkValid : (linkRegion cpu).Valid
  poolValid : ∀ op, (poolRegion sha cpu op).Valid
  stackCode : ∀ image : ImageId, (stackRegion cpu).Disjoint (imageRegion sha cpu image)
  outputCode : ∀ image : ImageId, (outputRegion cpu).Disjoint (imageRegion sha cpu image)
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion sha cpu op)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputPool : ∀ op, (outputRegion cpu).Disjoint (poolRegion sha cpu op)
  aliases : (outputRegion cpu).Disjoint (inputRegion cpu)
  readInput : CanRead (inputRegion cpu) authority
  readStack : CanRead (stackRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  readPool : ∀ op, CanRead (poolRegion sha cpu op) authority
  readLink : CanRead (linkRegion cpu) authority
  writeOutput : CanWrite (outputRegion cpu) authority
  /-- The last Fp addition reloads its own preliminary stores in coefficient one. -/
  reloadHigh : CanRead (Crypto.BlsFp2Mul.fieldRegion (cpu.regs.get .rsi + 48#64)) authority
  inputCanonical : (readCoefficients cpu.mem (inputRegion cpu).base).canonical
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  localCanonical : ∀ site : Site, canonical (x86Resume site cpu.rip) = true
  calleeCanonical : ∀ site : Site, canonical (x86Callee site cpu.rip) = true
  modulusValue : ∀ op, readWords (byteView cpu.mem) (poolRegion sha cpu op).base = modulusWords
  inverseValue : cpu.mem.readSize .q ((poolRegion sha cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (sha : Bool) (base : Val) extends Resources sha base where
  scopeAuthority : ScopedAuthority (parameters sha cpu) authority
  wx : ∀ p, authority.executable p → ¬ authority.writable p

def Invocation.placed {sha : Bool} {base : Val} (c : Invocation sha base) : Placed sha c.cpu c.cpu c.authority :=
  ⟨c.loaded, fun id => ⟨c.executeCode id, c.wx⟩⟩

theorem image_borrowed {sha : Bool} {base : Val} (c : Resources sha base) (id : ImageId)
    (i : Nat) (fits : i < byteLength (imageBytes sha id)) :
    (parameters sha c.cpu).protected (imageAddress sha c.cpu.rip id + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨id, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid id) _ fits⟩)

end Crypto.BlsFp2SquareStandard.X86_64
