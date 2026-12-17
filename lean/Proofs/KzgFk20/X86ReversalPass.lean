import Proofs.KzgFk20.X86ReversalEntry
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

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (Invocation codeRegion inputRegion)
open Crypto.KzgBitReversal.X86_64 (stackRegion scratchRegion)
open Crypto.Kzg.BatchInverse (Scratch)

open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
abbrev ReversePath (w : Session) (b : Bool) (s : Cpu) :=
  Crypto.KzgBitReversal.X86_64.Replay Crypto.KzgBitReversal.x86Instructions w.reverseBase (w.auth b) s
    (Crypto.KzgBitReversal.X86_64.callCode 7 144)

open Crypto.X86_64 (Event)
open Crypto.Baseline (Authority)
private theorem reversal_outside {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {ops : List Instr} {es : List Event}
    (run : Crypto.KzgBitReversal.X86_64.Replay bytes base a s ops es t)
    (p : Val) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := Crypto.KzgBitReversal.X86_64.local_memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)



structure ReversalPass (w : Session) (b : Bool) (s t : Cpu) (fs : Events) : Prop where
  path : w.ReversePath b s fs t
  ret : ChildReturn s t
  frame : ReturnFrame w.req w.frame (view s) (view t) w.req.points.Contains
  rev : G1Fft.Reversed w.req.points (view s) (view t) 7

theorem IntoReversal.restore (a : w.IntoReversal b o s es e) (r : w.ReversalImage b s)
    (path : w.ReversePath b s fs t)
    (ans : Crypto.KzgBitReversal.X86_64.NativeResult (a.invocation r) t) : w.ReversalPass b s t fs := by
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := 7) (stride := 144)
    (s.regs.get .rdi) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.regs.get .rdi) (view s).read8) at eq
  rw [a.arg0] at eq
  refine ⟨path,?_,⟨?_⟩,eq⟩
  · exact ⟨ans.abi.link,ans.abi.stack,ans.abi.live,ans.abi.saved 0,ans.abi.saved 1,ans.abi.saved 2,ans.abi.saved 3,ans.abi.saved 4,ans.abi.saved 5⟩
  · intro p hf hx
    rw [← a.arena_eq] at hx
    simpa [view,byteView,Arm64.Memory.ofFn,IntoReversal.invocation] using
      ans.outside p (fun h => h.elim hx (fun z => hf ((a.revScratch r).inside p z)))

theorem ReversalPass.ready (a : w.ReversalPass b s t fs) (h : w.Ready b s) :
    w.Ready b t ∧ ∀ p, (view t).perm p = (view s).perm p :=
  ⟨h.transport (reversal_outside a.path),fun _ => rfl⟩

def reversalCost := Crypto.KzgBitReversal.X86_64.stepBound 7 144

theorem reversal_pair (a : w.IntoReversal b o s es e) (g : w.IntoReversal b' u t es e)
    (r : w.ReversalImage b s) (q : w.ReversalImage b' t) :
    ∃ x y fs, w.ReversalPass b s x fs ∧ w.ReversalPass b' t y fs ∧ fs.length ≤ reversalCost := by
  have state := a.arg0.trans g.arg0.symm
  have len := a.arg1.trans g.arg1.symm
  have stride := a.arg2.trans g.arg2.symm
  have stack := a.stack.trans g.stack.symm
  obtain ⟨x,y,fs,p,j,bound,lft,rgt⟩ := Crypto.KzgBitReversal.X86_64.paired_at
    (a.invocation r) (g.invocation q) rfl rfl rfl state stack len stride
  exact ⟨x,y,fs,a.restore r p lft,g.restore q j rgt,bound⟩

#print axioms reversal_pair
#print axioms ReversalPass.ready

end Session

end Crypto.Kzg.Fk20.X86_64
