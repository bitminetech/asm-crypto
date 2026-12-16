import Proofs.KzgExtendedCells.Padding
import Proofs.KzgExtendedCells.Cells
import Proofs.KzgFft.X86Runtime
import Proofs.KzgExtendedCells.X86Code
import Proofs.KzgExtendedCells.X86EncodeRun
import Proofs.KzgRootsOfUnity.Qualified.X86Equal
import Proofs.KzgBitReversal.X86Equal

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper linkArea restrict)

def frame (s : Cpu) := stackRegion (s.regs.get .rsp) 392
def coeff (s : Cpu) := Crypto.Kzg.RootsOfUnity.outputRegion (s.regs.get .rdi) 4096
def output (s : Cpu) := Crypto.Kzg.RootsOfUnity.outputRegion (s.regs.get .rcx) 8192
def poly (s : Cpu) := Crypto.Kzg.RootsOfUnity.outputRegion (s.regs.get .rsi) 8192
def inverseFlag (base : Val) : Region := ⟨inputAddress base x86InverseDelta,8⟩
def transformBase (base : Val) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def encoderRegions (base : Val) : List Region :=
  [Crypto.Kzg.FrToBytes.X86_64.imageRegion (encodeBase base) .wrapper,
   Crypto.Kzg.FrToBytes.X86_64.imageRegion (encodeBase base) (.child .wrapper),
   Crypto.Kzg.FrToBytes.X86_64.imageRegion (encodeBase base) (.child .callee),
   Crypto.Kzg.FrToBytes.X86_64.constantsRegion (encodeBase base)]

def fftRegions (base : Val) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.x86MulDelta
  [inverseFlag base, ⟨fftBase base,459⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.x86AddDelta,104⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.x86SubDelta,100⟩,
   Crypto.Kzg.FrMul.X86_64.codeRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.x86ModulusOffset,40⟩] ++ encoderRegions base

def table (s : Cpu) := Crypto.Kzg.RootsOfUnity.outputRegion (s.regs.get .rdx) 8192
def childStack (s : Cpu) := s.regs.get .rsp - 64#64

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def childLink (s : Cpu) := regionSlice (frame s) 328 8
def codeRegion (profile : Profile) (base : Val) : Region := ⟨base, byteLength profile.bytes⟩

def rootsReferenceCpu (base : Val) (s : Cpu) : Cpu :=
  {s with regs := (s.regs.set .rsp (childStack s)).set .rdi (inputAddress base x86RootsOrderDelta)}

def orderRegion (profile : Profile) (base : Val) : Region :=
  ⟨inputAddress base profile.reversalOrderDelta, 8⟩
def strideRegion (profile : Profile) (base : Val) : Region :=
  ⟨inputAddress base profile.reversalStrideDelta, 8⟩

def fixedRegions (profile : Profile) (base : Val) (s : Cpu) : List Region :=
  incoming s :: codeRegion profile base :: Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ::
    orderRegion profile base :: strideRegion profile base ::
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase base) (rootsReferenceCpu base s)).drop 1 ++ fftRegions base ++ [coeff s]

def scope (profile : Profile) (base : Val) (s : Cpu) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions profile base s, r.Contains p
  exclusive p := (frame s).Contains p ∨ (table s).Contains p ∨ (poly s).Contains p ∨ (output s).Contains p

structure Invocation (profile : Profile) (base : Val) (s : Cpu) where
  authority : Authority
  pc : s.rip = base
  live : s.ms = none
  stackSpace : 392 ≤ (s.regs.get .rsp).toNat
  align : (s.regs.get .rsp).toNat % 16 = 8
  destinationAligned : (s.regs.get .rdx).toNat % 8 = 0
  rootsAligned : (rootsBase base).toNat % 8 = 0
  inputAligned : (inputAddress base x86RootsOrderDelta).toNat % 8 = 0
  orderAligned : (orderRegion profile base).base.toNat % 8 = 0
  strideAligned : (strideRegion profile base).base.toNat % 8 = 0
  rootOrder : s.mem.readSize .q (inputAddress base x86RootsOrderDelta) = 8192#64
  reverseOrder : s.mem.readSize .q (orderRegion profile base).base = 8192#64
  reverseStride : s.mem.readSize .q (strideRegion profile base).base = 32#64
  returnAddress : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  fixedValid : ∀ r ∈ fixedRegions profile base s, r.Valid
  tableValid : (table s).Valid
  polyValid : (poly s).Valid
  polyAligned : (s.regs.get .rsi).toNat % 8 = 0
  canonicalInput : Crypto.Kzg.Fft.Canonical (coeff s) (Crypto.X86_64.byteView s.mem) 4096
  coeffAligned : (s.regs.get .rdi).toNat % 8 = 0
  outputAligned : (s.regs.get .rcx).toNat % 8 = 0
  outputValid : (output s).Valid
  outputPoly : (output s).Disjoint (poly s)
  outputTable : (output s).Disjoint (table s)
  stackOutput : (frame s).Disjoint (output s)
  outputFixed : ∀ r ∈ fixedRegions profile base s, (output s).Disjoint r
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  polyFixed : ∀ r ∈ fixedRegions profile base s, (poly s).Disjoint r
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : (Crypto.X86_64.byteView s.mem).read64 (inverseFlag base).base = 0#64
  frameFixed : ∀ r ∈ fixedRegions profile base s, (frame s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions profile base s, (table s).Disjoint r
  frameTable : (frame s).Disjoint (table s)
  readable : ∀ p, (scope profile base s).protected p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope profile base s).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope profile base s) authority
  encoderCode : ∀ r : Crypto.Kzg.FrToBytes.X86_64.Image, loaded r.bytes (r.address (encodeBase base)) s
  encoderExecute : ∀ r : Crypto.Kzg.FrToBytes.X86_64.Image, CodeAuthority r.bytes (r.address (encodeBase base)) authority
  parentCode : loaded profile.bytes base s
  parentExecute : CodeAuthority profile.bytes base authority
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) s
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) authority
  rootsCode : ∀ r : Wrapper, loaded r.bytes (r.address (rootsBase base)) s
  rootsExecute : ∀ r : Wrapper, CodeAuthority r.bytes (r.address (rootsBase base)) authority
  multiplyCode : Crypto.Kzg.FrMul.X86_64.loaded (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) s
  multiplyExecute : CodeAuthority Crypto.Kzg.FrMul.x86Instructions
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) authority
  generator : s.mem.readSize .q (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.generatorLiteral (rootsBase base)).base = 7#64
  radix : (Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.FrFromU64.X86_64.radixRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fromU64Base (rootsBase base))).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base))) = Crypto.Kzg.FrSub.modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  rootExponent : ∀ i : Fin 4, s.mem.readSize .q
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.poolAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
    Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableOnePool (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem (Crypto.Kzg.FrPow.X86_64.linkedOne
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.powerBase (rootsBase base))).base = Crypto.Kzg.FrInverse.oneWords

theorem Invocation.frame_valid {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem child_link_base (s : Cpu) : (childLink s).base = childStack s := by
  unfold childLink frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.link_in_frame {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ∀ p, (childLink s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)

theorem roots_stack_partition {s t : Cpu} (stack : t.regs.get .rsp = childStack s) :
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stackArea t = regionSlice (frame s) 0 328 := by
  rw [frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.regs.get .rsp - 328#64, 328⟩ : Region) = ⟨s.regs.get .rsp - 392#64, 328⟩
  rw [stack, childStack, BitVec.sub_sub]
  rfl

theorem Invocation.roots_stack_in_frame {profile : Profile} {base : Val} {s t : Cpu} (c : Invocation profile base s)
    (stack : t.regs.get .rsp = childStack s) :
    ∀ p, (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stackArea t).Contains p → (frame s).Contains p := by
  rw [roots_stack_partition stack]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 328 ≤ 392; decide)

end Crypto.Kzg.ExtendedCells.X86_64
