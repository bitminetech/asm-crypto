import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Carried
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Transfer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86CallSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

def Unaltered (fixed : Region → Prop) (s u : Cpu) :=
  ∀ r, fixed r → Same (byteView s.mem) (byteView u.mem) r

def wrapperRegion (base : Address) : Region := ⟨base,byteLength x86Instructions⟩

/-- The loader fixes executable bytes and immutable data. The count literal
is checked separately from the argument register that points to it. -/
structure LoopImage (base : Address) (fixed : Region → Prop) (adx : Bool) (auth : Authority) (s : Cpu) : Prop where
  listed : fixed (wrapperRegion base)
  count : fixed (countLiteral base)
  word : (byteView s.mem).read64 (countLiteral base).base = 64#64
  aligned : (countLiteral base).base.toNat % 8 = 0
  text : CodeAuthority x86Instructions base auth
  wrapper : ∀ u, Unaltered fixed s u → loaded x86Instructions base u
  branches : BranchTargets base
  target : ∀ c : CallSite, canonical (c.target base) = true
  returnPC : ∀ c : CallSite, canonical (c.link base) = true
  validator : ∀ u, Unaltered fixed s u →
    ValidatorImage fixed (CallSite.validate.target base) adx auth u
  parser : ∀ u, Unaltered fixed s u →
    Crypto.Kzg.BlobToPoly.X86_64.ComputeCellsImage (CallSite.parse.target base) auth u
  immutable : ∀ u : Cpu, u.regs.get .rsi = (countLiteral base).base →
    ∀ r ∈ Crypto.Kzg.BlobToPoly.X86_64.fixedRegions (CallSite.parse.target base) u,
      fixed r ∨ r = Crypto.Kzg.BlobToPoly.X86_64.linkArea u

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}

theorem Carried.image (a : Carried b stk fixed s u) : Unaltered fixed s u :=
  fun r hr p hit => a.shared p (.inr ⟨r,hr,hit⟩)

theorem LoopImage.held (image : LoopImage base fixed adx auth s)
    (space : Allocation b q stk fixed) :
    ∀ n < byteLength x86Instructions, (ownership b stk fixed).protected (base + BitVec.ofNat 64 n) :=
  fun n lt => .inl (.inr ⟨_,image.listed,
    caller_region_contains_offset _ (space.constantsValid _ image.listed) n lt⟩)

theorem LoopImage.link (image : LoopImage base fixed adx auth s) (c : CallSite) :
    canonical (c.link base) = true := image.returnPC c

theorem LoopImage.installed (image : LoopImage base fixed adx auth s)
    (space : Allocation b q (stack s) fixed) (same : Carried b (stack s) fixed s u)
    (p : Iteration.Pending base b q j k v) (l : Launch s v u j.site.call base) :
    j.Installed fixed base adx auth u := by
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
