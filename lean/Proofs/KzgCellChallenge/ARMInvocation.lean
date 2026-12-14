import Proofs.KzgChallenge.ARMAcceleratedEntry
import Proofs.KzgCellChallenge.ARMDomain
import Proofs.KzgCellChallenge.Request
import Proofs.KzgFrFromDigest.ARMPath
import Proofs.HMACSHA256.ARM64ShaEntry

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

abbrev Word := BitVec 64

inductive Routine
  | wrapper | sha | digest | multiply | entry

def shaBase (image : Image) (base : Word) : Word := base + BitVec.ofInt 64 image.linked.shaOffset
def digestBase (image : Image) (base : Word) : Word := base + BitVec.ofInt 64 image.linked.digestOffset
def multiplyBase (image : Image) (base : Word) : Word :=
  Crypto.Kzg.FrFromDigest.ARM64.multiplyBase (digestBase image base)

def Image.fast : Image → Bool
  | .linuxShaProbe | .linuxShaRunner | .windowsShaProbe | .windowsShaRunner | .macosShaProbe => true
  | _ => false

def hashRegion (image : Image) (base : Word) : Region :=
  ⟨shaBase image base, if image.fast then 960 else 896⟩

def text (image : Image) (base : Word) : Routine → Arm64.Program
  | .wrapper => Crypto.HMACSHA256.ARM64.programAt (routine image) base
  | .entry => Crypto.HMACSHA256.ARM64.programAt ⟨0, image.artifact.instructions⟩ (base - 64#64)
  | .sha => if image.fast then Crypto.ARM64.SHA.program (shaBase image base)
      else Crypto.ARM64.Imported.program (shaBase image base)
  | .digest => Crypto.Kzg.FrFromDigest.ARM64.codeImage (digestBase image base)
  | .multiply => Crypto.Kzg.FrMul.ARM64.program (multiplyBase image base)

def domainRegion (base : Word) : Region := ⟨base + 9280#64, 16⟩

def codeRegions (image : Image) (base work : Word) : List Region :=
  let fr := digestBase image base
  [⟨base - 64#64, 64⟩, ⟨work - 8#64, 8⟩, ⟨base, 348⟩, domainRegion base, hashRegion image base,
    Crypto.Kzg.FrFromDigest.ARM64.codeRegion fr, Crypto.Kzg.FrFromDigest.ARM64.multiplyRegion fr,
    Crypto.Kzg.FrFromDigest.ARM64.radixRegion fr, Crypto.Kzg.FrFromDigest.ARM64.constantsRegion fr]

def frame (s : State) : Region := stackRegion s.sp 512

structure Invocation (image : Image) (base : Word) where
  cpu : State
  args : Inputs
  request : args.Layout
  requestAddress : cpu.readReg64 .x1 = request.base
  encoded : EncodedRequest cpu.mem args request
  pc : cpu.pc = base
  baseAligned : base.toNat % 16 = 0
  running : cpu.status = .Running
  stackAligned : cpu.sp.toNat % 16 = 0
  stackAvailable : 512 ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  geometry : Geometry args request (codeRegions image base (cpu.readReg64 .x2)) (cpu.readReg64 .x0) (cpu.readReg64 .x2) (frame cpu)
  readable : ∀ p, (scope request (codeRegions image base (cpu.readReg64 .x2)) (cpu.readReg64 .x0) (cpu.readReg64 .x2) (frame cpu)).protected p →
    cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope request (codeRegions image base (cpu.readReg64 .x2)) (cpu.readReg64 .x0) (cpu.readReg64 .x2) (frame cpu)).exclusive p →
    cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope request (codeRegions image base (cpu.readReg64 .x2)) (cpu.readReg64 .x0) (cpu.readReg64 .x2) (frame cpu)) cpu.mem
  load : ∀ r, (text image base r).CodeLoaded cpu.mem
  literalLow : cpu.mem.read64 (domainRegion base).base = domainLow
  literalHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = domainHigh
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (digestBase image base)).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (digestBase image base)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (digestBase image base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

def Invocation.scope {image : Image} {base : Word} (c : Invocation image base) : BorrowScope :=
  Crypto.Kzg.CellChallenge.scope c.request (codeRegions image base (c.cpu.readReg64 .x2)) (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu)

theorem Invocation.read_shared {image : Image} {base : Word} (c : Invocation image base)
    {r : Region} (member : r ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)))
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    c.cpu.mem.canRead (r.base + BitVec.ofNat 64 off) bytes = true :=
  caller_region_read _ _ (c.geometry.valid _ (List.mem_append_left _ member))
    (fun p touched => c.readable p (.inl ⟨r, member, touched⟩)) off bytes fits

theorem Invocation.write_exclusive {image : Image} {base : Word} (c : Invocation image base)
    {r : Region} (member : r ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu))
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    c.cpu.mem.canWrite (r.base + BitVec.ofNat 64 off) bytes = true :=
  caller_region_write _ _ (c.geometry.valid _ (List.mem_append_right _ member))
    (fun p touched => c.writable p ⟨r, member, touched⟩) off bytes fits

end Crypto.Kzg.CellChallenge.ARM64
