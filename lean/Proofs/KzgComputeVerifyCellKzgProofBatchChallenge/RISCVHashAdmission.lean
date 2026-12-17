import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashFront

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.HMACSHA256.RISCV64 (ShaCode)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

structure ImageFacts (image : Image) (base : Address) (cpu : Crypto.RISCV64.CPU) : Prop where
  wrapper : loaded image.chunks (base + 64#64) cpu
  bodyPlacement : ChunkCodePlacement image.chunks (base + 64#64) cpu.mem
  hash : ShaCode (shaBase image (base + 64#64)) cpu.mem
  domainLow : cpu.mem.read64 (domainRegion (base + 64#64)).base = 0x414243475a4b4352#64
  domainHigh : cpu.mem.read64 ((domainRegion (base + 64#64)).base + 8#64) = 0x5f31565f5f484354#64
  digestImage : Digest.Loaded (digestBase image (base + 64#64)) cpu
  digestAlign : (digestBase image (base + 64#64)).toNat % 2 = 0
  multiplyAlign : (Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image (base + 64#64))).toNat % 2 = 0
  radixAlign : (Crypto.Kzg.FrFromDigest.RISCV64.radixRegion (digestBase image (base + 64#64))).base.toNat % 8 = 0
  constantsAlign : (Crypto.Kzg.FrFromDigest.RISCV64.constantRegion (digestBase image (base + 64#64))).base.toNat % 8 = 0

variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {s : Crypto.RISCV64.CPU}
    (a : HashEntry b q es base s)
    {stk : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stk fixed (frame s) (codeRegions image (base + 64#64) (work s)))
    (space : Allocation b q stk fixed)
    (facts : ImageFacts image base (a.clip image))
    (read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true)
    (ram : ∀ p, (ownership b stk fixed).protected p → RAMWindow p 1)

noncomputable def enough : Enough image base := by
  have d := a.grants child
  let v := a.narrowed child space
  exact {
    toEntry := v.entry
    sufficient := v.sufficient
    stackAvailable := a.room
    geometry := a.geometry child space
    readable := fun p hit => restrict_byte_read hit (read p (d.protects p hit))
    writable := fun p hit => restrict_byte_write hit (write p (d.exclusive p hit))
    permissions := restricted_scope (invocationScope image base a.entry) s.mem
    ram := fun p hit => ram p (d.protects p hit)
    wrapper := facts.wrapper
    bodyPlacement := facts.bodyPlacement
    hash := facts.hash
    domainLow := facts.domainLow
    domainHigh := facts.domainHigh
    digestImage := facts.digestImage
    digestAlign := facts.digestAlign
    multiplyAlign := facts.multiplyAlign
    radixAlign := facts.radixAlign
    constantsAlign := facts.constantsAlign
  }

#print axioms enough
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry
