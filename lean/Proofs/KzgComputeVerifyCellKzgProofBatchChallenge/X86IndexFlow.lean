import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexArgs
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
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}
open Crypto.KzgCellIndices.X86_64 (instructions)

structure IndexImage (r : Runtime base b q fixed adx auth) : Prop where
  listed : fixed ⟨CallSite.indices.target base,39⟩
  text : ∀ j < byteLength instructions,
    canonical (CallSite.indices.target base + BitVec.ofNat 64 j) = true ∧
    auth.executable (CallSite.indices.target base + BitVec.ofNat 64 j)
  rom : ∀ u, Unaltered fixed r.start u →
    Crypto.Poly1305.X86_64.loaded instructions (CallSite.indices.target base) u

namespace IndexImage

theorem admit_call (m : IndexImage r) (a : Available r x)
    (pending : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) :
    IndexEntry b q (stack r.start) fixed (CallSite.indices.target base) x.cpu := by
  refine l.indices r.entry pending.work pending.input pending.count m.listed
    (r.image.link _) (m.rom _ a.carried.image)

def resources (m : IndexImage r) (x : Point) :
    IndexEntry.Resources b (stack r.start) fixed (base := (CallSite.indices.target base)) x.cpu where
  env := r.env
  auth := auth
  execute := m.text
  rights := r.rights

end IndexImage
open IndexImage

structure IndexRun (r : Runtime base b q fixed adx auth) (tick : Nat) (x : Point) (es : Trace)
    (y : Point) : Prop where
  image : IndexImage r
  incoming : Available r x
  entry : IndexEntry b q (stack r.start) fixed (CallSite.indices.target base) x.cpu
  actual : IndexEntry.Checked entry r.entry.regions (image.resources x) tick es y.cpu

namespace IndexRun

theorem execute_checked (m : IndexImage r) (a : Available r x)
    (p : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) (tick : Nat) :
    ∃ y, IndexRun r tick x (IndexEntry.publicTrace b q (CallSite.indices.target base) x.cpu) y := by
  have h := m.admit_call a p l
  obtain ⟨u,actual⟩ := IndexEntry.execute_checked h r.entry.regions (m.resources x) tick
  exact ⟨⟨u⟩,m,a,h,actual⟩

variable (h : IndexRun r tick x es y)
include h

theorem carried : Carried b (stack r.start) fixed x.cpu y.cpu := by
  exact ⟨fun p hit => h.actual.keeps p (.inl hit)⟩

theorem held : HeldFrame r.start b x.cpu y.cpu := by
  refine ⟨fun p hit => h.actual.keeps p (.inr (.inl (r.entry.spill_inside p hit))),
    fun p hit => h.actual.keeps p (.inr (.inr (.inr hit))),?_⟩
  have result := h.actual.result
  exact result.platform

theorem arrive (p : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) :
    Active r y ∧ Working y.cpu b q q.m ∧ y.cpu.rip = CallSite.indices.link base ∧
      statusWord y.cpu = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number := by
  obtain ⟨pc,word,abi,same⟩ := l.indices_return r.entry h.entry h.actual
  have available : Available r y :=
    ⟨h.incoming.carried.trans h.carried,abi.live⟩
  exact ⟨⟨available,by rw [abi.stack,← l.sp,l.frame.level];unfold Runtime.top;bv_omega⟩,
    (p.work.resume abi same).1,pc,word⟩

#print axioms execute_checked
#print axioms held
#print axioms arrive
end IndexRun
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
