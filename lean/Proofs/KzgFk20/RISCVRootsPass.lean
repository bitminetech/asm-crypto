import Proofs.KzgFk20.RISCVCompressRights
import Proofs.KzgFk20.RISCVRootsEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (stackArea tableArea)

structure RootsPass (w : Session) (b : Bool) (u t : CPU) (fs : Events) : Prop where
  path : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedReplay w.rootBase u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) w.req.roots.Contains
  result : RootsOfUnity.Prefix (view t) w.req.roots.base 128 128

theorem ToRoots.restore (a : w.ToRoots b st m s u es)
    (run : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedReplay w.rootBase (Crypto.BlsFp6Mul.RISCV64.view (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope w.rootBase u 128) u) fs v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Returned w.rootBase (Crypto.BlsFp6Mul.RISCV64.view (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope w.rootBase u 128) u) v 128) : ∃ t, w.RootsPass b u t fs := by
  obtain ⟨t,path,seen,frame⟩ := run.restore (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope w.rootBase u 128) u rfl
  subst v
  have back : ChildReturn u t := ⟨out.pc,out.stack,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,out.saved 7,out.saved 8⟩
  refine ⟨t,path,back,⟨?_⟩,?_⟩
  · intro p hf hr
    apply frame p
    change ¬((stackArea u).Contains p ∨ (tableArea u 128).Contains p)
    rw [a.launch.table]
    exact fun h => h.elim (fun hit => hf ((a.launch.scratch a.setup.room).inside p hit)) hr
  · rw [← a.launch.arg1]
    have written : RootsOfUnity.Prefix (restrictMem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope w.rootBase u 128) t.mem) (u.reg 11#5) 128 128 := out.written
    simpa only [RootsOfUnity.Prefix,view,Crypto.P256.ModAdd.RISCV64.readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs,restricted_read64] using written

def rootsBound := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 128

theorem roots_pair (a : w.ToRoots b st m s u es) (g : w.ToRoots b' st' n t v es) :
    ∃ x y fs, w.RootsPass b u x fs ∧ w.RootsPass b' v y fs ∧ fs.length ≤ rootsBound := by
  have stack := a.launch.stack.trans g.launch.stack.symm
  have order := a.launch.arg0.trans g.launch.arg0.symm
  have dest := a.launch.arg1.trans g.launch.arg1.symm
  obtain ⟨_,_,fs,bound,l,r,p,q⟩ := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.bounded_roots
    a.invoke.borrowed g.invoke.borrowed stack order dest
  obtain ⟨x,i⟩ := a.restore l p
  obtain ⟨y,j⟩ := g.restore r q
  exact ⟨x,y,fs,i,j,bound⟩

#print axioms roots_pair

end Session

end Crypto.Kzg.Fk20.RISCV64
