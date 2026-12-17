import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashFront

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure ImageFacts (image : Image) (base : Address) (cpu : Arm64.State) : Prop where
  load : ∀ r, (programs image base r).CodeLoaded cpu.mem
  literalLow : cpu.mem.read64 (domainRegion (base + 64#64)).base = domainLow
  literalHigh : cpu.mem.read64 ((domainRegion (base + 64#64)).base + 8#64) = domainHigh
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (digestBase image (base + 64#64))).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (digestBase image (base + 64#64))).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (digestBase image (base + 64#64))).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  inside : ∀ r, ∀ i < (programs image base r).code.length,
    ∃ region ∈ regions image base cpu, region.Contains ((programs image base r).base + BitVec.ofNat 64 i)

variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {s : Arm64.State}
    (a : HashEntry b q es base s)
    {stk : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stk fixed (frame s) (regions image base s))
    (space : Allocation b q stk fixed)
    (facts : ImageFacts image base s)
    (read : ∀ p, (ownership b stk fixed).protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, (ownership b stk fixed).exclusive p → s.mem.canWrite p 1 = true)

def enough : Enough image base := by
  have d := a.grants child
  have held (r) (i : Nat) (lt : i < (programs image base r).code.length) :
      (entryScope image a.entry).protected ((programs image base r).base + BitVec.ofNat 64 i) := by
    obtain ⟨region,member,hit⟩ := facts.inside r i lt
    exact .inl ⟨region,List.mem_append_right _ member,hit⟩
  exact {
    toEntry := a.entry
    sufficient := a.sufficient
    stackAvailable := a.room
    front := ⟨facts.load .entry,held .entry,a.front_grants child space read write⟩
    geometry := a.geometry child space
    readable := fun p hit => read p (d.protects p hit)
    writable := fun p hit => write p (d.exclusive p hit)
    codeHeld := held
    load := facts.load
    literalLow := facts.literalLow
    literalHigh := facts.literalHigh
    radix := facts.radix
    modulus := facts.modulus
    inverse := facts.inverse
  }

#print axioms enough
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry
