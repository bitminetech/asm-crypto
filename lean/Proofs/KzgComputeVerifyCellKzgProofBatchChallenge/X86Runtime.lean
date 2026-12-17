import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LoopImage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemEnd
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemStart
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

structure Runtime (base : Address) (b : Buffers) (q : Request) (fixed : Region → Prop) (adx : Bool) (auth : Authority) where
  start : Cpu
  entry : EntryData start b q fixed
  image : LoopImage base fixed adx auth start
  env : Crypto.X86_64.Environment (ownership b (stack start) fixed)
  rights : AccessRights b (stack start) fixed auth
  scope : ScopedAuthority (ownership b (stack start) fixed) auth

structure Point where
  cpu : Cpu

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

def Runtime.top (r : Runtime base b q fixed adx auth) := r.start.regs.get .rsp - 72#64

structure Available (r : Runtime base b q fixed adx auth) (x : Point) : Prop where
  carried : Carried b (stack r.start) fixed r.start x.cpu
  live : x.cpu.ms = none

structure Active (r : Runtime base b q fixed adx auth) (x : Point) : Prop extends Available r x where
  level : x.cpu.regs.get .rsp = r.top

variable {x y z : Point}

theorem Active.inside (a : Active r x) :
    ∀ p, (locals x.cpu).Contains p → (stack r.start).Contains p := by
  have eq : locals x.cpu = locals (saved r.start) := by
    rw [locals,locals,saved,framed_stack,a.level]
    rfl
  rw [eq]
  exact r.entry.local_inside

def Active.context (a : Active r x) : IndexMark.Context base b (stack r.start) fixed x.cpu where
  env := r.env
  code := r.image.wrapper _ a.carried.image
  held := r.image.held r.entry.regions
  auth := auth
  rights := r.rights
  scope := r.scope
  text := r.image.text
  inside := a.inside

def Segment (r : Runtime base b q fixed adx auth) (tick : Nat) (x : Point) (es : Trace) (y : Point) : Prop :=
  LinkedSchedule (mainFamily base) auth r.env tick x.cpu es y.cpu ∧
  Allowed (ownership b (stack r.start) fixed) es

theorem Active.step (a : Active r x)
    (path : a.context.Segment tick es u) (allowed : Allowed (ownership b (stack r.start) fixed) es)
    (live : u.ms = none)
    : ∃ y, y.cpu = u ∧ Segment r tick x es y ∧ Available r y := by
  have kept := a.carried.trans (a.context.carried r.entry.regions path allowed)
  exact ⟨⟨u⟩,rfl,⟨path,allowed⟩,kept,live⟩

theorem Active.move (a : Active r x) (actual : a.context.Executed tick es v u)
    (level : u.regs.get .rsp = x.cpu.regs.get .rsp)
    (live : u.ms = none) :
    ∃ y, y.cpu = u ∧ Segment r tick x es y ∧ Active r y := by
  obtain ⟨y,eq,path,available⟩ := a.step actual.path actual.allowed live
  exact ⟨y,eq,path,available,by rw [eq,level,a.level]⟩

#print axioms Active.step
#print axioms Active.move
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
