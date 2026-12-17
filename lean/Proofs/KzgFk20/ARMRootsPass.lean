import Proofs.KzgFk20.ARMRootsEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (frameArea tableArea)

structure RootsPass (w : Session) (b : Bool) (u t : State) (fs : Events) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt w.rootBase) u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) w.req.roots.Contains
  result : RootsOfUnity.Prefix (view t) w.req.roots.base 128 128

theorem ToRoots.restore (a : w.ToRoots b st m s u es)
    (run : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt w.rootBase) (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.borrowedState w.rootBase u 128) fs v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.FkReturned (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.borrowedState w.rootBase u 128) v 128) : ∃ t, w.RootsPass b u t fs := by
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path (scope := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope w.rootBase u 128) run u rfl
  subst v
  have back : ChildReturn u t := ⟨out.pc,out.stack,out.live,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,out.saved 7,out.saved 8⟩
  refine ⟨t,path,back,⟨?_⟩,?_⟩
  · intro p hf hr
    apply frame p
    change ¬((frameArea u).Contains p ∨ (tableArea u 128).Contains p)
    rw [a.launch.table]
    exact fun h => h.elim (fun hit => hf ((a.launch.scratch a.setup.room).inside p hit)) hr
  · rw [← a.launch.arg1]
    have written : RootsOfUnity.Prefix (restrictMem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope w.rootBase u 128) t.mem) (u.readReg64 .x1) 128 128 := out.written
    simpa only [RootsOfUnity.Prefix,view,Crypto.P256.ModAdd.RISCV64.readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs,restricted_read64] using written

def rootsBound := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 128

theorem roots_pair (a : w.ToRoots b st m s u es) (g : w.ToRoots b' st' n t v es) :
    ∃ x y fs, w.RootsPass b u x fs ∧ w.RootsPass b' v y fs ∧ fs.length ≤ rootsBound := by
  have stack := a.launch.stack.trans g.launch.stack.symm
  have order := a.launch.arg0.trans g.launch.arg0.symm
  have dest := a.launch.arg1.trans g.launch.arg1.symm
  obtain ⟨_,_,fs,bound,l,r,p,q⟩ := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.bounded_fk_roots
    a.invoke.borrowed g.invoke.borrowed stack order dest (a.launch.ret.trans g.launch.ret.symm)
  obtain ⟨x,i⟩ := a.restore l p
  obtain ⟨y,j⟩ := g.restore r q
  exact ⟨x,y,fs,i,j,bound⟩

#print axioms roots_pair

end Session

end Crypto.Kzg.Fk20.ARM64
