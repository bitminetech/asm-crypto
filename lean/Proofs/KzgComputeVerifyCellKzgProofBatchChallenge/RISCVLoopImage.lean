import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCarried
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVTransfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCallSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

def Unaltered (fixed : Region → Prop) (s u : CPU) :=
  ∀ r, fixed r → Same s.mem u.mem r

def wrapperRegion (base : Address) : Region := ⟨base,byteLength riscvInstructions + 2⟩

/-- The loader fixes executable bytes and immutable data. The count literal
is checked separately from the argument register that points to it. -/
structure LoopImage (base : Address) (fixed : Region → Prop) (s : CPU) : Prop where
  listed : fixed (wrapperRegion base)
  count : fixed (countLiteral base)
  word : s.mem.read64 (countLiteral base).base = 64#64
  aligned : (countLiteral base).base.toNat % 8 = 0
  wrapper : ∀ u, Unaltered fixed s u → Loaded (images base) u.mem
  place : ∀ u, Unaltered fixed s u → ChunkCodePlacement riscvInstructions base u.mem
  exec : ∀ u, Unaltered fixed s u → CodeGrants riscvInstructions base u
  align : base.toNat % 2 = 0
  validator : ∀ u, Unaltered fixed s u →
    ValidatorImage fixed (CallSite.validate.target base) u
  parser : ∀ u, Unaltered fixed s u →
    Crypto.Kzg.BlobToPoly.RISCV64.ComputeCellsImage (CallSite.parse.target base) u
  code : ∀ j, fixed (Crypto.Kzg.BlobToPoly.RISCV64.imageArea (CallSite.parse.target base) j)
  pool : fixed (Crypto.Kzg.BlobToPoly.RISCV64.poolArea (CallSite.parse.target base))
  radix : fixed (Crypto.Kzg.BlobToPoly.RISCV64.radixArea (CallSite.parse.target base))

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}

theorem Carried.image (a : Carried b stk fixed s u) : Unaltered fixed s u :=
  fun r hr p hit => a.shared p (.inr ⟨r,hr,hit⟩)

theorem LoopImage.held (image : LoopImage base fixed s)
    (space : Allocation b q stk fixed) :
    ∀ n < byteLength riscvInstructions + 2, (ownership b stk fixed).protected (base + BitVec.ofNat 64 n) :=
  fun n lt => .inl (.inr ⟨_,image.listed,
    caller_region_contains_offset _ (space.constantsValid _ image.listed) n lt⟩)

theorem LoopImage.link (image : LoopImage base fixed s) (c : CallSite) :
    (c.link base).toNat % 2 = 0 := by
  have h := image.align
  cases c <;> simp only [CallSite.link,CallSite.offset,BitVec.toNat_add,BitVec.toNat_ofNat,
    riscvValidateCall,riscvIndicesCall,riscvProofCall,riscvParseCall,riscvHashCall,riscvEncodeCall] <;> omega

theorem LoopImage.installed (image : LoopImage base fixed s)
    (space : Allocation b q (stack s) fixed) (same : Carried b (stack s) fixed s u)
    (p : Iteration.Pending base b q j k v) (l : Launch s v u j.site.call base) :
    j.Installed fixed base u := by
  cases j with
  | commit => exact image.validator u same.image
  | proof => exact image.validator u same.image
  | cell =>
    refine ⟨image.parser u same.image,?_,image.aligned,
      image.code,image.pool,image.radix,image.count⟩
    have count := (same.image _ image.count).word (space.constantsValid _ image.count) 0
      (by change 0+8 ≤ 8;decide)
    simpa using count.trans (by simpa using image.word)

#print axioms LoopImage.link
#print axioms LoopImage.installed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
