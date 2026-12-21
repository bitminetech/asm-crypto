import Proofs.KzgFk20.ARMRootsPass
import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

abbrev Log := List InstructionObservation

structure Back (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved0 : t.readReg64 .x19 = s.readReg64 .x19
  saved1 : t.readReg64 .x20 = s.readReg64 .x20
  saved2 : t.readReg64 .x21 = s.readReg64 .x21
  saved3 : t.readReg64 .x22 = s.readReg64 .x22
  saved4 : t.readReg64 .x23 = s.readReg64 .x23
  saved5 : t.readReg64 .x24 = s.readReg64 .x24
  saved6 : t.readReg64 .x25 = s.readReg64 .x25
  saved7 : t.readReg64 .x26 = s.readReg64 .x26

variable {root : Address} {s t v : State} {log : Log}

structure Generated {root : Address} {s : State} (_j : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root s 8192)
    (log : Log) (t : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt root) s log t
  back : Back s t
  frame : ∀ p, ¬(Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea s).Contains p →
    ¬(Crypto.Kzg.RootsOfUnity.Qualified.ARM64.tableArea s 8192).Contains p →
    t.mem.cells p = s.mem.cells p
  values : RootsOfUnity.Prefix t.mem (s.readReg64 .x1) 8192 8192

theorem restore (j : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root s 8192)
    (run : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt root) (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.borrowedState root s 8192) log v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.FkReturned (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.borrowedState root s 8192) v 8192) :
    ∃ t, Generated j log t := by
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope root s 8192) run s rfl
  subst v
  have back : Back s t :=
    ⟨out.pc,out.stack,out.live,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,out.saved 7,out.saved 8,out.saved 9⟩
  refine ⟨_,path,back,fun p hf hr => frame p (fun hit => hit.elim hf hr),?_⟩
  have written : RootsOfUnity.Prefix (restrictMem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope root s 8192) t.mem)
      (s.readReg64 .x1) 8192 8192 := out.written
  simpa only [RootsOfUnity.Prefix,Crypto.P256.ModAdd.RISCV64.readLimbs,
    Crypto.P256.ModAdd.ARM64.readLimbs,restricted_read64] using written

def rootBound := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 8192

theorem generate (j : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root s 8192) (k : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root t 8192)
    (stack : s.sp = t.sp)
    (input : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v log, Generated j log u ∧ Generated k log v ∧ log.length ≤ rootBound := by
  obtain ⟨_,_,log,bound,left,right,p,q⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.bounded_fk_roots
      j.borrowed k.borrowed stack input dest link
  obtain ⟨u,a⟩ := restore j left p
  obtain ⟨v,b⟩ := restore k right q
  exact ⟨u,v,log,a,b,bound⟩

#print axioms restore
#print axioms generate
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
