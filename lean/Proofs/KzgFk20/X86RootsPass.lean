import Proofs.KzgFk20.X86RootsEntry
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

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (stackArea tableArea linkArea)

abbrev rootAuth (w : Session) (b : Bool) (u : Cpu) := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict (w.auth b) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.scope w.rootBase u 128)

structure RootsPass (w : Session) (b : Bool) (u t : Cpu) (fs : Events) : Prop where
  path : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedReplay w.rootBase (w.rootAuth b u) u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) w.req.roots.Contains
  result : RootsOfUnity.Prefix (view t) w.req.roots.base 128 128

theorem ToRoots.restore (a : w.ToRoots b st m s u es)
    (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedReplay w.rootBase (w.rootAuth b u) u fs v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Returned a.invoke.borrowed v) : ∃ t, w.RootsPass b u t fs := by
  have frame (p) (no : ¬(Crypto.Kzg.RootsOfUnity.Qualified.X86_64.scope w.rootBase u 128).exclusive p) :=
    Evaluate.X86_64.same_cells (run.keeps_unwritable p (fun h => no h.2))
  have path := run
  have back : ChildReturn u v := ⟨out.pc,out.stack,out.live,out.saved 0,out.saved 1,out.saved 2,out.saved 3,out.saved 4,out.saved 5⟩
  refine ⟨v,path,back,⟨?_⟩,?_⟩
  · intro p hf hr
    apply frame p
    change ¬((stackArea u).Contains p ∨ (tableArea u 128).Contains p)
    rw [a.launch.table]
    exact fun h => h.elim (fun hit => hf ((a.launch.scratch a.setup.room).inside p hit)) hr
  · rw [← a.launch.arg1]
    exact out.written

def rootsBound := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound 128

theorem roots_pair (a : w.ToRoots b st m s u es) (g : w.ToRoots b' st' n t v es) :
    ∃ x y fs, w.RootsPass b u x fs ∧ w.RootsPass b' v y fs ∧ fs.length ≤ rootsBound := by
  have stack := a.launch.stack.trans g.launch.stack.symm
  have order := a.launch.arg0.trans g.launch.arg0.symm
  have dest := a.launch.arg1.trans g.launch.arg1.symm
  obtain ⟨_,_,fs,bound,l,r,p,q⟩ := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.bounded_roots
    a.invoke.borrowed g.invoke.borrowed stack order dest
  obtain ⟨x,i⟩ := a.restore l p
  obtain ⟨y,j⟩ := g.restore r q
  exact ⟨x,y,fs,i,j,bound⟩

#print axioms roots_pair

end Session

end Crypto.Kzg.Fk20.X86_64
