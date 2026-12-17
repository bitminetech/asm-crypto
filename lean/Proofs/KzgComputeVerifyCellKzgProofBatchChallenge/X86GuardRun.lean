import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86GuardSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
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

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}
open Crypto.Poly1305.X86_64 (localAccesses)

open Crypto.Kzg.ComputeCells.X86_64 (linked_keeps)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

def Runtime.beginAt (r : Runtime base b q fixed adx auth) : Point := ⟨r.start⟩

structure Beginning (r : Runtime base b q fixed adx auth) (x : Point) : Prop where
  cpu : x.cpu = r.start
  pc : r.start.rip = base

structure FramedPoint (r : Runtime base b q fixed adx auth) (x : Point) : Prop where
  active : Active r x
  saved : Same (byteView (saved r.start).mem) (byteView x.cpu.mem) (spill r.start)
  output : Same (byteView r.start.mem) (byteView x.cpu.mem) b.output
  scratch : Same (byteView r.start.mem) (byteView x.cpu.mem) b.scratch
  fixedCPU : platformState x.cpu = platformState r.start

theorem FramedPoint.move (a : FramedPoint r x) (live : Active r y)
    (h : HeldFrame r.start b x.cpu y.cpu)
    (space : Same (byteView x.cpu.mem) (byteView y.cpu.mem) b.scratch) : FramedPoint r y :=
  ⟨live,a.saved.trans h.spills,a.output.trans h.output,a.scratch.trans space,
    h.platform.trans a.fixedCPU⟩

namespace Beginning
variable (a : Beginning r x)
include a

theorem guard (tick : Nat) :
    ∃ y, Segment r tick x (Block.entry.trace r.start) y ∧ FramedPoint r y ∧
      Coupled (ownership b (stack r.start) fixed) (afterGuard r.start) y.cpu := by
  have pos : Located base .entry r.start := by
    change r.start.rip = base + 0#64
    simp [a.pc]

  have target : canonical (r.start.rip + 505#64) = true := by
    rw [a.pc]; exact r.image.branches (.leave .shortSpace)
  obtain ⟨cap,k,_⟩ := entry_decision r.entry.arguments r.entry.regions.toValid r.entry.live target
  have pre := r.entry.opened cap k

  have step := Block.entry.replay pos (r.image.wrapper _ (fun _ _ _ _ => rfl)) r.image.text
    (GuardTrace.verified r.entry r.rights) pre.live
  obtain ⟨m,run,kept,allowed⟩ := schedule r.env tick r.scope (r.image.held r.entry.regions) step
  let y : Point := ⟨{afterGuard r.start with mem := m}⟩
  have path : Segment r tick x (Block.entry.trace r.start) y := by
    unfold Segment; rw [a.cpu];exact ⟨run,allowed⟩
  have carry : Carried b (stack r.start) fixed r.start y.cpu := by
    constructor
    intro p hit
    apply same_cell_of_read
    apply linked_keeps run (fun k z => r.env.keeps k z p (.inl hit))
    exact fun e he write => r.entry.regions.apart p hit ((allowed e he).2.1 p write)
  have same : Coupled (ownership b (stack r.start) fixed) (afterGuard r.start) y.cpu :=
    Coupled.of_kept (afterGuard r.start) m kept
  have ok : Active r y := ⟨⟨carry,pre.live⟩,pre.stack⟩
  have plat := path.platform
  rw [a.cpu] at plat

  have hold := same.held r.entry
  exact ⟨y,path,⟨ok,pre.spillKept.trans hold.spills,
    (pre.outside _ r.entry.regions.stackOutput).trans hold.output,
    (pre.outside _ r.entry.regions.stackStorage).trans
      (fun p hit => same.cell p (.inr (.inr (.inl hit)))),plat⟩,same⟩

#print axioms guard
end Beginning
#print axioms FramedPoint.move
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
