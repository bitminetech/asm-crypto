import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCarried
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMTransfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCallSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

def Unaltered (fixed : Region → Prop) (s u : State) :=
  ∀ r, fixed r → Same s.mem u.mem r

def wrapperRegion (base : Address) : Region := ⟨base,624⟩

/-- The loader fixes executable bytes and immutable data. The count literal
is checked separately from the argument register that points to it. -/
structure LoopImage (base : Address) (fixed : Region → Prop) (s : State) : Prop where
  listed : fixed (wrapperRegion base)
  count : fixed (countLiteral base)
  word : s.mem.read64 (countLiteral base).base = 64#64
  aligned : (countLiteral base).base.toNat % 8 = 0
  wrapper : ∀ u, Unaltered fixed s u → (imageAt base .wrapper).CodeLoaded u.mem
  align : base.toNat % 4 = 0
  validator : ∀ u, Unaltered fixed s u →
    ValidatorImage fixed (CallSite.validate.target base) u
  parser : ∀ u, Unaltered fixed s u →
    Crypto.Kzg.BlobToPoly.ARM64.ComputeCellsImage (CallSite.parse.target base) u
  immutable : ∀ u : State, u.readReg64 .x1 = (countLiteral base).base →
    ∀ r ∈ Crypto.Kzg.BlobToPoly.ARM64.fixedRegions (CallSite.parse.target base) u,
      fixed r

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

theorem Carried.image (a : Carried b stk fixed s u) : Unaltered fixed s u :=
  fun r hr p hit => a.shared p (.inr ⟨r,hr,hit⟩)

theorem LoopImage.held (image : LoopImage base fixed s)
    (space : Allocation b q stk fixed) :
    ∀ n < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 n) :=
  fun n lt => .inl (.inr ⟨_,image.listed,
    caller_region_contains_offset _ (space.constantsValid _ image.listed) n lt⟩)

theorem LoopImage.link (image : LoopImage base fixed s) (c : CallSite) :
    (c.link base).toNat % 4 = 0 := by
  have h := image.align
  cases c <;> simp only [CallSite.link,CallSite.offset,BitVec.toNat_add,BitVec.toNat_ofNat,
    arm64ValidateCall,arm64IndicesCall,arm64ProofCall,arm64ParseCall,arm64HashCall,arm64EncodeCall] <;> omega

theorem LoopImage.installed (image : LoopImage base fixed s)
    (space : Allocation b q (stack s) fixed) (same : Carried b (stack s) fixed s u)
    (p : Iteration.Pending base b q j k v) (l : Launch s v u j.site.call base) :
    j.Installed fixed base u := by
  cases j with
  | commit => exact image.validator u same.image
  | proof => exact image.validator u same.image
  | cell =>
    refine ⟨image.parser u same.image,?_,image.aligned,
      image.immutable _ (l.second.trans p.args.2.1)⟩
    have count := (same.image _ image.count).word (space.constantsValid _ image.count) 0
      (by change 0+8 ≤ 8;decide)
    simpa using count.trans (by simpa using image.word)

#print axioms LoopImage.link
#print axioms LoopImage.installed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
