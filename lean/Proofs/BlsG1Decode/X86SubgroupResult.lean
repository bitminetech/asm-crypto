import Proofs.BlsG1Decode.X86SubgroupLiterals

namespace Crypto.BlsG1Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1InSubgroup.X86_64 hiding fullStack instructionBound
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsG1Uncompress.X86_64 (callerPoint)

structure SubgroupReturn {base : Val} (c : Caller (subgroupBase base)) (s : Cpu) (es : List Event) : Prop where
  run : LinkedReplay (family c.adx base) c.invocation.authority c.invocation.cpu es s
  value : NativeResult c.invocation s
  platform : platformState s = platformState c.invocation.cpu
  frame : ∀ p, ¬(ownedStack c.invocation.cpu).Contains p → ¬(outputRegion c.invocation.cpu).Contains p →
    s.mem.read p = c.invocation.cpu.mem.read p

private theorem subgroup_return {base : Val} (c : Caller (subgroupBase base)) {s es}
    (path : LinkedReplay (linkedFamily c.adx (subgroupBase base)) c.invocation.clipped c.invocation.cpu es s)
    (result : NativeResult c.invocation s) :
    SubgroupReturn c s es := by
  refine ⟨?_, result, path.keeps_platform, ?_⟩
  · exact embed_subgroup (weaken path (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1))
  · intro p stack output
    exact path.keeps_unwritable p (fun h => h.2.elim output stack)

theorem subgroup_return_pair {base : Val} (a b : Caller (subgroupBase base))
    (same : SamePublic a b) :
    ∃ es x y, SubgroupReturn a x es ∧ SubgroupReturn b y es ∧
      es.length = BlsG1InSubgroup.X86_64.instructionBound a.adx := by
  obtain ⟨x, y, es, count, runA, runB, resultA, resultB⟩ := completed_pair a b same
  exact ⟨es, x, y, subgroup_return a runA resultA, subgroup_return b runB resultB, count⟩

end Crypto.BlsG1Decode.X86_64
