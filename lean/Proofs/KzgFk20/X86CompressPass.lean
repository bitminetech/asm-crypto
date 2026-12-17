import Proofs.BlsG1Compress.X86Equal
import Proofs.KzgFk20.X86CompressEntry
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

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)

def compressAuth (w : Session) (b : Bool) (u : Cpu) : Crypto.Baseline.Authority :=
  ⟨fun p => (w.auth b).readable p ∧ (Crypto.BlsG1Compress.X86_64.scope w.compressBase u).protected p,
   fun p => (w.auth b).writable p ∧ (Crypto.BlsG1Compress.X86_64.scope w.compressBase u).exclusive p,
   fun p => (w.auth b).executable p ∧ Crypto.BlsG1Compress.X86_64.imageMember w.compressBase u p⟩

abbrev CompressPath (w : Session) (b : Bool) (u : Cpu) := Crypto.X86_64.Linked.LinkedReplay (Crypto.BlsG1Compress.X86_64.linked w.compressBase (Crypto.BlsG1Compress.X86_64.affineEntry u)) (w.compressAuth b u) u

structure CompressPass (w : Session) (b : Bool) (u t : Cpu) (fs : Events) (e : Nat) : Prop where
  path : w.CompressPath b u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) (proofSlot w.req.out e).Contains
  result : (readWords (view t) (proofSlot w.req.out e).base).bytes =
    Crypto.BlsG1Compress.reference (readPoint (view u) (pointSlot w.req.points e).base)

theorem ToCompress.pass (a : ToCompress rom w b st m n s u es e)
    (run : w.CompressPath b u fs t) (res : Crypto.BlsG1Compress.X86_64.SerialResult u t) :
    ∃ t, w.CompressPass b u t fs e := by
  have path := run
  have frame (p) (no : ¬(Crypto.BlsG1Compress.X86_64.scope w.compressBase u).exclusive p) :=
    Evaluate.X86_64.same_cells (run.keeps_unwritable p (fun h => no h.2))
  have val := res.value
  have ret : ChildReturn u t := ⟨res.returns,res.stack,res.live,res.saved 0,res.saved 1,res.saved 2,res.saved 3,res.saved 4,res.saved 5⟩
  have area := a.launch.regions
  have point : Crypto.BlsG1Compress.X86_64.point u = readPoint (view u) (pointSlot w.req.points e).base := by
    rw [← a.launch.arg0]
    exact Crypto.BlsSkToPk.X86_64.point_read u
  rw [area.2,point] at val
  refine ⟨t,path,ret,⟨?_⟩,?_⟩
  · intro p hf ho
    apply frame p
    change ¬((Crypto.BlsG1Compress.X86_64.output u).Contains p ∨ (Crypto.BlsG1Compress.X86_64.frame u).Contains p)
    rw [area.2]
    exact fun h => h.elim ho (fun hit => hf ((a.launch.scratch a.setup.room).inside p hit))
  · simpa only [view,readWords,Crypto.X86_64.byteView_read64,Crypto.BlsFpMul.X86_64.readLimbs] using val

def compressBound := Crypto.BlsG1Compress.X86_64.instructionBound

variable {k k' : Arm64.Memory}
theorem compress_pair (a : ToCompress rom w b st m k s u es e) (g : ToCompress rom w b' st' n k' t v es e) :
    ∃ x y fs, w.CompressPass b u x fs e ∧ w.CompressPass b' v y fs e ∧ fs.length ≤ compressBound := by
  have same : Crypto.BlsG1Compress.X86_64.SamePublic u v :=
    ⟨a.launch.stack.trans g.launch.stack.symm,a.launch.arg0.trans g.launch.arg0.symm,
      a.launch.arg1.trans g.launch.arg1.symm,a.launch.ret.trans g.launch.ret.symm⟩
  obtain ⟨_,_,fs,bound,l,r,p,q⟩ := Crypto.BlsG1Compress.X86_64.completed_pair
    (Crypto.BlsG1Compress.X86_64.clip a.caller) (Crypto.BlsG1Compress.X86_64.clip g.caller)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨x,i⟩ := a.pass l p
  obtain ⟨y,j⟩ := g.pass r q
  exact ⟨x,y,fs,i,j,bound⟩

#print axioms compress_pair

end Session

end Crypto.Kzg.Fk20.X86_64
