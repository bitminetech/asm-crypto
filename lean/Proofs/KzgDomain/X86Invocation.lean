import Proofs.KzgDomain.X86Wrapper
import Proofs.KzgRootsOfUnity.X86Equal
import Proofs.KzgBitReversal.X86Equal

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.X86_64 (Wrapper linkArea restrict)

def frame (s : Cpu) := stackRegion (s.regs.get .rsp) 360
def table (s : Cpu) := Crypto.Kzg.RootsOfUnity.outputRegion (s.regs.get .rdi) 4096
def childStack (s : Cpu) := s.regs.get .rsp - 64#64

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def childLink (s : Cpu) := regionSlice (frame s) 296 8
def codeRegion (base : Val) : Region := ⟨base, byteLength x86Instructions⟩

def rootsReferenceCpu (s : Cpu) : Cpu := {s with regs := s.regs.set .rsp (childStack s)}

def fixedRegions (base : Val) (s : Cpu) : List Region :=
  incoming s :: codeRegion base :: Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase base) ::
    (Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootsReferenceCpu s)).drop 1

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (frame s).Contains p ∨ (table s).Contains p

structure Invocation (base : Val) (s : Cpu) where
  authority : Authority
  pc : s.rip = base
  live : s.ms = none
  stackSpace : 360 ≤ (s.regs.get .rsp).toNat
  align : (s.regs.get .rsp).toNat % 16 = 8
  destinationAligned : (s.regs.get .rdi).toNat % 8 = 0
  rootsAligned : (rootsBase base).toNat % 8 = 0
  returnAddress : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  fixedValid : ∀ r ∈ fixedRegions base s, r.Valid
  tableValid : (table s).Valid
  frameFixed : ∀ r ∈ fixedRegions base s, (frame s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions base s, (table s).Disjoint r
  frameTable : (frame s).Disjoint (table s)
  readable : ∀ p, (scope base s).protected p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope base s).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope base s) authority
  stableWX : ∀ p, authority.executable p → ¬authority.writable p
  parentCode : loaded x86Instructions base s
  parentExecute : CodeAuthority x86Instructions base authority
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase base) s
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase base) authority
  rootsCode : ∀ r : Wrapper, loaded r.bytes (r.address (rootsBase base)) s
  rootsExecute : ∀ r : Wrapper, CodeAuthority r.bytes (r.address (rootsBase base)) authority
  multiplyCode : Crypto.Kzg.FrMul.X86_64.loaded (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) s
  multiplyExecute : CodeAuthority Crypto.Kzg.FrMul.x86Instructions
    (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) authority
  radix : (Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.FrFromU64.X86_64.radixRegion (Crypto.Kzg.RootsOfUnity.X86_64.fromU64Base (rootsBase base))).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s
    (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base))) = Crypto.Kzg.FrSub.modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.X86_64.multiplyBase (rootsBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  rootExponent : ∀ i : Fin 4, s.mem.readSize .q
    (Crypto.Kzg.RootsOfUnity.X86_64.poolAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
    Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.X86_64.tableOnePool (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem (Crypto.Kzg.FrInverse.X86_64.linkedOne
    (Crypto.Kzg.RootsOfUnity.X86_64.powerAnchor (rootsBase base))).base = Crypto.Kzg.FrInverse.oneWords

theorem Invocation.frame_valid {base : Val} {s : Cpu} (c : Invocation base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem child_link_base (s : Cpu) : (childLink s).base = childStack s := by
  unfold childLink frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.link_in_frame {base : Val} {s : Cpu} (c : Invocation base s) :
    ∀ p, (childLink s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 296 + 8 ≤ 360; decide)

theorem roots_stack_partition {s t : Cpu} (stack : t.regs.get .rsp = childStack s) :
    Crypto.Kzg.RootsOfUnity.X86_64.stackArea t = regionSlice (frame s) 0 296 := by
  rw [frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.regs.get .rsp - 296#64, 296⟩ : Region) = ⟨s.regs.get .rsp - 360#64, 296⟩
  rw [stack, childStack, BitVec.sub_sub]
  rfl

theorem Invocation.roots_stack_in_frame {base : Val} {s t : Cpu} (c : Invocation base s)
    (stack : t.regs.get .rsp = childStack s) :
    ∀ p, (Crypto.Kzg.RootsOfUnity.X86_64.stackArea t).Contains p → (frame s).Contains p := by
  rw [roots_stack_partition stack]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 296 ≤ 360; decide)

end Crypto.Kzg.Domain.X86_64
