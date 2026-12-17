import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.DigestStorage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestWide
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

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
namespace DigestArgs.Sent
variable {a : Sent r entries tick x y v} {m : DigestImage r image} {df : x.cpu.flags.df = false}
    {k : Nat} (h : a.Wide m df k es z)

theorem storage (a : Sent r entries tick x y v) (m : DigestImage r image) (df : x.cpu.flags.df = false)
    (p : Address) (hit : (a.ready m df).scope.exclusive p) :
    b.scratch.Contains p ∨ (Crypto.Kzg.CellChallenge.X86_64.frame y.cpu).Contains p := by
  rw [HashEntry.guard_scope] at hit
  exact (a.admitted df m).data.storage hit

include h
theorem Wide.cells (p : Address) (hit : (ownership b (stack r.start) fixed).protected p)
    (away : ¬(a.ready m df).scope.exclusive p) :
    (byteView z.cpu.mem).cells p = (byteView y.cpu.mem).cells p :=
  same_cell_of_read (h.keeps p hit away)

theorem Wide.carried : Carried b (stack r.start) fixed y.cpu z.cpu := by
  constructor
  · intro p shared
    exact h.cells p (.inl shared) (fun own =>
      r.entry.regions.apart p shared ((a.delegate m df).exclusive p own))

theorem Wide.saved :
    Same (byteView x.cpu.mem) (byteView z.cpu.mem) (spill r.start) ∧
    Same (byteView x.cpu.mem) (byteView z.cpu.mem) b.output := by
  refine ⟨a.held.spills.trans ?_,a.held.output.trans ?_⟩
  · intro p hit
    have inside := r.entry.spill_inside p hit
    apply h.cells p (.inr (.inl inside))
    intro own
    rcases a.storage m df p own with scratch|stackHit
    · exact r.entry.regions.stackStorage p ⟨inside,scratch⟩
    · exact a.launch.frame.separate 568 (by decide) p ⟨stackHit,hit⟩
  · intro p hit
    apply h.cells p (.inr (.inr (.inr hit)))
    intro own
    rcases a.storage m df p own with scratch|stackHit
    · exact r.entry.regions.separate p ⟨scratch,hit⟩
    · exact r.entry.regions.stackOutput p ⟨a.launch.frame.inside 568 (by decide) p stackHit,hit⟩

theorem Wide.active : Active r z := by
  refine ⟨⟨a.incoming.carried.trans h.carried,h.result.live⟩,?_⟩
  change z.cpu.regs.get .rsp = r.start.regs.get .rsp - 72#64
  have sp : z.cpu.regs.get .rsp = y.cpu.regs.get .rsp + 8#64 := h.result.stack
  rw [sp,a.launch.frame.level]
  bv_omega

#print axioms Wide.saved
#print axioms Wide.active
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
