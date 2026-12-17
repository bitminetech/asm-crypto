import Proofs.KzgFk20.X86Fill
import Proofs.KzgFk20.X86LinearLoop
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

structure Padded (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : Cpu) : Prop where
  here : w.At b s 369 128
  stable : w.StableAt m s
  data : Building w.req st m (view s) 128

def padOut (d : Nat) (s : Cpu) := rounds d (execute padStart s)
def padEvents (d : Nat) (s : Cpu) := parentTrace padStart s ++ fillTrace d (execute padStart s)

theorem LinearAt.beginPad (a : w.LinearAt b st m s 63) (one : One m w.source) :
    w.Parent b s (parentTrace padStart s) (execute padStart s) ∧
    w.Filling b (execute padStart s) 63 ∧ view (execute padStart s) = view s :=
  a.here.ready.fill_start a.here.mark.toWorking a.here.mark.pc (w.pool.keep one a.stable.frame)

theorem LinearAt.pad (a : w.LinearAt b st m s 63) (one : One m w.source) (d : Nat) (total : 63+d = 128) :
    w.Parent b s (padEvents d s) (padOut d s) ∧ Preserved w.req w.frame (view s) (view (padOut d s)) ∧
      w.Padded b st m (padOut d s) := by
  obtain ⟨path,fill,mem⟩ := a.beginPad one
  have run := fill.many (Nat.le_refl 63) d total
  have keep := (Preserved.same (r := w.req) (f := w.frame) mem).trans run.saved
  have full := path.append run.path
  exact ⟨full,keep,run.done,a.stable.parent (b := b) full keep,run.result st m (by rw [mem];exact a.data)⟩

theorem LinearAt.pad_pair (a : w.LinearAt b st m s 63) (g : w.LinearAt b' st' n t 63)
    (one : One m w.source) (two : One n w.source) (d : Nat) (total : 63+d = 128) :
    padEvents d s = padEvents d t ∧ (padEvents d s).length = 1 + fillCost d := by
  have head := padStart_public (a.here.pcEq g.here) (a.here.spEq g.here) a.here.mark.live g.here.mark.live
  have tail := (a.beginPad one).2.1.many_pair (g.beginPad two).2.1 (Nat.le_refl 63) d total
  unfold padEvents
  exact ⟨by rw [head.1,tail.1],by rw [List.length_append,head.2,tail.2]⟩

def prefixBound := linearBound 63 0 + (1 + fillCost 65)

structure Prepared (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : Cpu) (es : Events) : Prop where
  path : w.LinearWalk b s es t
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.Padded b st m t

theorem LinearAt.prepare_pair (a : w.LinearAt b st m s 0) (g : w.LinearAt b' st' n t 0)
    (left : LinearSetup rom w b m) (right : LinearSetup rom w b' n)
    (input : w.req.Inputs st m) (other : w.req.Inputs st' n)
    (same : w.req.coefficients m = w.req.coefficients n)
    (one : One m w.source) (two : One n w.source) :
    ∃ x y es, w.Prepared b st m s x es ∧ w.Prepared b' st' n t y es ∧ es.length ≤ prefixBound := by
  obtain ⟨x,y,es,p,q,k⟩ := a.all_pair g left right input other same 63 rfl
  obtain ⟨path,keep,after⟩ := p.done.pad one 65 rfl
  obtain ⟨path',keep',after'⟩ := q.done.pad two 65 rfl
  obtain ⟨trace,len⟩ := p.done.pad_pair q.done one two 65 rfl
  refine ⟨padOut 65 x,padOut 65 y,es ++ padEvents 65 x,⟨p.path.append (.main path),p.keep.trans keep,after⟩,?_,?_⟩
  · rw [trace];exact ⟨q.path.append (.main path'),q.keep.trans keep',after'⟩
  · rw [List.length_append,len]
    exact Nat.add_le_add_right k _

#print axioms LinearAt.prepare_pair

end Session

end Crypto.Kzg.Fk20.X86_64
