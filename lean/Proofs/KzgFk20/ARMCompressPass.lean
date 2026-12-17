import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Compress.ARMEqual
import Proofs.KzgFk20.ARMCompressEntry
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

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)

abbrev CompressPath (w : Session) (b : Bool) (u : State) := Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsG1Compress.ARM64.imageAt w.compressBase) u

structure CompressPass (w : Session) (b : Bool) (u t : State) (fs : Events) (e : Nat) : Prop where
  path : w.CompressPath b u fs t
  platform : Crypto.BlsG1Compress.ARM64.Platform u t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) (proofSlot w.req.out e).Contains
  result : (readWords (view t) (proofSlot w.req.out e).base).bytes =
    Crypto.BlsG1Compress.reference (readPoint (view u) (pointSlot w.req.points e).base)

theorem ToCompress.pass (a : ToCompress rom w b st m n s u es e)
    (run : Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsG1Compress.ARM64.imageAt w.compressBase)
      (Crypto.BlsG1Compress.ARM64.clip a.caller).cpu fs v)
    (res : Crypto.BlsG1Compress.ARM64.SerialResult w.compressBase (Crypto.BlsG1Compress.ARM64.clip a.caller).cpu v) :
    ∃ t, w.CompressPass b u t fs e := by
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := Crypto.BlsG1Compress.ARM64.scope w.compressBase u) run u rfl
  subst v
  have bytes := res.value
  change (readWords (restrictMem (Crypto.BlsG1Compress.ARM64.scope w.compressBase u) t.mem) (Crypto.BlsG1Compress.ARM64.output u).base).bytes =
    Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.ARM64.point (Crypto.BlsFp12Mul.ARM64.view (Crypto.BlsG1Compress.ARM64.scope w.compressBase u) u)) at bytes
  have val : (readWords t.mem (Crypto.BlsG1Compress.ARM64.output u).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.ARM64.point u) := by
    rw [Crypto.BlsG1Compress.ARM64.field_words_view] at bytes
    have src : Crypto.BlsG1Compress.ARM64.point (Crypto.BlsFp12Mul.ARM64.view (Crypto.BlsG1Compress.ARM64.scope w.compressBase u) u) = Crypto.BlsG1Compress.ARM64.point u := by
      simp only [Crypto.BlsG1Compress.ARM64.point,Crypto.BlsG1Compress.ARM64.input,Crypto.BlsFp12Mul.ARM64.view_reg,Crypto.BlsFp12Mul.ARM64.view_mem,
        Crypto.BlsG1Compress.ARM64.field_words_view]
    rw [src] at bytes
    exact bytes
  have ret : ChildReturn u t := ⟨res.returns,res.abi.stack,res.live,congrFun res.abi.nonvolatile 1,congrFun res.abi.nonvolatile 2,congrFun res.abi.nonvolatile 3,congrFun res.abi.nonvolatile 4,congrFun res.abi.nonvolatile 5,congrFun res.abi.nonvolatile 6,congrFun res.abi.nonvolatile 7⟩
  have area := a.launch.regions
  have point : Crypto.BlsG1Compress.ARM64.point u = readPoint (view u) (pointSlot w.req.points e).base := by
    rw [← a.launch.arg0]
    rfl
  rw [area.2,point] at val
  refine ⟨t,path,Crypto.BlsG1Compress.ARM64.platform_of_view (Crypto.BlsG1Compress.ARM64.scope w.compressBase u) (Crypto.BlsG1Compress.ARM64.platform_of_abi res.abi),ret,⟨?_⟩,?_⟩
  · intro p hf ho
    apply frame p
    change ¬((Crypto.BlsG1Compress.ARM64.output u).Contains p ∨ (Crypto.BlsG1Compress.ARM64.frame u).Contains p)
    rw [area.2]
    exact fun h => h.elim ho (fun hit => hf ((a.launch.scratch a.setup.room).inside p hit))
  · exact val

def compressBound := 1087 + Crypto.BlsG1Affine.ARM64.instructionBound

variable {k k' : Arm64.Memory}
theorem compress_pair (a : ToCompress rom w b st m k s u es e) (g : ToCompress rom w b' st' n k' t v es e) :
    ∃ x y fs, w.CompressPass b u x fs e ∧ w.CompressPass b' v y fs e ∧ fs.length ≤ compressBound := by
  have same : Crypto.BlsG1Compress.ARM64.SamePublic u v :=
    ⟨a.launch.stack.trans g.launch.stack.symm,a.launch.arg0.trans g.launch.arg0.symm,
      a.launch.arg1.trans g.launch.arg1.symm,a.launch.ret.trans g.launch.ret.symm⟩
  obtain ⟨_,_,fs,bound,l,r,p,q⟩ := Crypto.BlsG1Compress.ARM64.completed_pair
    (Crypto.BlsG1Compress.ARM64.clip a.caller) (Crypto.BlsG1Compress.ARM64.clip g.caller)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨x,i⟩ := a.pass l p
  obtain ⟨y,j⟩ := g.pass r q
  exact ⟨x,y,fs,i,j,bound⟩

#print axioms compress_pair

end Session

end Crypto.Kzg.Fk20.ARM64
