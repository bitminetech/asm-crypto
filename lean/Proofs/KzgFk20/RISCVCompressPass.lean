import Proofs.BlsG1Compress.RISCVEqual
import Proofs.KzgFk20.RISCVCompressRights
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

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)

abbrev CompressPath (w : Session) (b : Bool) (u : CPU) := Crypto.BlsG1Compress.RISCV64.FullPath w.compressBase u u

structure CompressPass (w : Session) (b : Bool) (u t : CPU) (fs : Events) (e : Nat) : Prop where
  path : w.CompressPath b u fs t
  witness : ∃ (c : Crypto.BlsG1Compress.RISCV64.Caller w.compressBase), ∃ ev x y z, c.cpu = u ∧
    Crypto.BlsG1Compress.RISCV64.SerialPath (Crypto.BlsG1Compress.RISCV64.clip c) ev x y z ∧
    fs = ev.all ∧ Crypto.BlsG1Compress.RISCV64.Restored c u
      (Crypto.BlsG1Compress.RISCV64.returned (Crypto.BlsG1Compress.RISCV64.emitted z)) fs t
  fixed : ∀ r, r = 3#5 ∨ r = 4#5 → t.reg r = u.reg r
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) (proofSlot w.req.out e).Contains
  result : (readWords (view t) (proofSlot w.req.out e).base).bytes =
    Crypto.BlsG1Compress.reference (readPoint (view u) (pointSlot w.req.points e).base)

theorem ToCompress.pass (a : ToCompress rom w b st m n s u es e)
    {ev : Crypto.BlsG1Compress.RISCV64.Events} {x y z : CPU} (run : Crypto.BlsG1Compress.RISCV64.SerialPath (Crypto.BlsG1Compress.RISCV64.clip a.caller) ev x y z) :
    ∃ t, w.CompressPass b u t ev.all e := by
  obtain ⟨t,done⟩ := Crypto.BlsG1Compress.RISCV64.restoreCompression a.caller run
  have res := run.result
  rw [done.clipped] at res
  have path := done.path
  have frame := done.frame
  have bytes := res.bytes
  change (Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem (Crypto.BlsG1Compress.RISCV64.scope w.compressBase u) t.mem) (Crypto.BlsG1Compress.RISCV64.output u).base).bytes =
    Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.RISCV64.point (Crypto.BlsFp6Mul.RISCV64.view (Crypto.BlsG1Compress.RISCV64.scope w.compressBase u) u)) at bytes
  have val : (Crypto.BlsFpMul.RISCV64.readLimbs t.mem (Crypto.BlsG1Compress.RISCV64.output u).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.RISCV64.point u) := by
    have src : Crypto.BlsG1Compress.RISCV64.point (Crypto.BlsFp6Mul.RISCV64.view (Crypto.BlsG1Compress.RISCV64.scope w.compressBase u) u) = Crypto.BlsG1Compress.RISCV64.point u := by
      simp only [Crypto.BlsG1Compress.RISCV64.point,Crypto.BlsFp6Mul.RISCV64.view_mem,Crypto.BlsG1Compress.RISCV64.limbs_view]
      rfl
    rw [Crypto.BlsG1Compress.RISCV64.limbs_view,src] at bytes
    exact bytes
  have ret : ChildReturn u t := ⟨res.pc,res.stack,res.saved 2,res.saved 3,res.saved 4,res.saved 5,res.saved 6,res.saved 7,res.saved 8⟩
  have area := a.launch.regions
  have point : Crypto.BlsG1Compress.RISCV64.point u = readPoint (view u) (pointSlot w.req.points e).base := by
    rw [← a.launch.arg0]
    exact Crypto.BlsSkToPk.RISCV64.point_read u
  rw [area.2,point] at val
  refine ⟨t,path,⟨a.caller,ev,x,y,z,rfl,run,rfl,done⟩,?_,ret,⟨?_⟩,?_⟩
  · rintro r (rfl|rfl)
    · exact res.fixed 3#5 (by decide)
    · exact res.fixed 4#5 (by decide)
  · intro p hf ho
    apply frame p
    change ¬((Crypto.BlsG1Compress.RISCV64.output u).Contains p ∨ (Crypto.BlsG1Compress.RISCV64.frame u).Contains p)
    rw [area.2]
    exact fun h => h.elim ho (fun hit => hf ((a.launch.scratch a.setup.room).inside p hit))
  · exact val

def compressBound := Crypto.BlsG1Compress.RISCV64.instructionBound

variable {k k' : Arm64.Memory}
theorem compress_pair (a : ToCompress rom w b st m k s u es e) (g : ToCompress rom w b' st' n k' t v es e) :
    ∃ x y fs, w.CompressPass b u x fs e ∧ w.CompressPass b' v y fs e ∧ fs.length ≤ compressBound := by
  have same : Crypto.BlsG1Compress.RISCV64.SamePublic u v :=
    ⟨a.launch.stack.trans g.launch.stack.symm,a.launch.arg0.trans g.launch.arg0.symm,
      a.launch.arg1.trans g.launch.arg1.symm,a.launch.ret.trans g.launch.ret.symm⟩
  obtain ⟨j,h,_,_,_,_,_,_,eq,l,r⟩ := Crypto.BlsG1Compress.RISCV64.complete_pair
    (Crypto.BlsG1Compress.RISCV64.clip a.caller) (Crypto.BlsG1Compress.RISCV64.clip g.caller)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨x,i⟩ := a.pass l
  obtain ⟨y,j'⟩ := g.pass r
  exact ⟨x,y,_,i,by rw [eq];exact j',l.bound⟩

#print axioms compress_pair

end Session

end Crypto.Kzg.Fk20.RISCV64
