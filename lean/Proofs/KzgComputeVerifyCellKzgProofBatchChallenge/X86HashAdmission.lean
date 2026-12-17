import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashFront

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open X86 (canonical)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (clipped_scoped)

structure ImageFacts (image : Image) (base : Address) (auth : Authority) (cpu : X86.Cpu) : Prop where
  bodyCode : loaded (chunks image) (base + 64#64) cpu
  loadedRoutine : (routine image).Loaded (base + 64#64) cpu.mem.read
  hashLoaded : HashLoaded image (base + 64#64) cpu
  domainLow : cpu.mem.readSize .q (domainRegion (base + 64#64)).base = 0x414243475a4b4352#64
  domainHigh : cpu.mem.readSize .q ((domainRegion (base + 64#64)).base + 8#64) = 0x5f31565f5f484354#64
  digestImage : Digest.Loaded (callTarget image (base + 64#64) false) cpu
  radixAlign : (Crypto.Kzg.FrFromDigest.X86_64.radixRegion (callTarget image (base + 64#64) false)).base.toNat % 8 = 0
  poolAlign : (Crypto.Kzg.FrFromDigest.X86_64.constantsRegion (callTarget image (base + 64#64) false)).base.toNat % 8 = 0
  exec : ∀ r ∈ executableRegions image (base + 64#64), ∀ p, r.Contains p → auth.executable p

variable {b : Buffers} {q : Request} {es : Array CellChallenge.Entry}
    {base : Address} {auth : Authority} {s : X86.Cpu}
    (a : HashEntry b q es base auth s)
    {stk : Region} {fixed : Region → Prop} {image : Image}
    (child : Nested b q stk fixed (frame s) (entryRegions image base s))
    (space : Allocation b q stk fixed)
    (facts : ImageFacts image base auth s)
    (read : ∀ p, (ownership b stk fixed).protected p → canonical p = true ∧ auth.readable p)
    (write : ∀ p, (ownership b stk fixed).exclusive p → canonical p = true ∧ auth.writable p)

def enough : Enough image base := by
  have d := a.grants child
  let v := a.narrowed child space
  have exec (r : Region) (hr : r ∈ executableRegions image (base + 64#64))
      (p : Address) (hit : r.Contains p) : (a.clip image).executable p := by
    have listed : r ∈ entryRegions image base s := List.mem_append_right _ hr
    exact ⟨facts.exec r hr p hit,.inl ⟨r,List.mem_append_right _ listed,hit⟩⟩
  exact {
    toEntry := v.entry
    sufficient := v.sufficient
    availableStack := a.room
    geometry := a.geometry child space
    linkageSeparate := a.separate_link child space
    canonicalData := fun p hit => (read p (d.protects p hit)).1
    grants := clipped_scoped auth (entryScope image base a.entry) _ (fun _ h => h)
    readable := fun p hit => ⟨(read p (d.protects p hit)).2,hit⟩
    writable := fun p hit => ⟨(write p (d.exclusive p hit)).2,hit⟩
    executable := exec
    executableReadonly := fun p ex wr => a.text.separate p ex.1 wr.1
    bodyCode := facts.bodyCode
    loadedRoutine := facts.loadedRoutine
    hashLoaded := facts.hashLoaded
    domainLow := facts.domainLow
    domainHigh := facts.domainHigh
    digestImage := facts.digestImage
    radixAlign := facts.radixAlign
    poolAlign := facts.poolAlign
  }

#print axioms enough
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.HashEntry
