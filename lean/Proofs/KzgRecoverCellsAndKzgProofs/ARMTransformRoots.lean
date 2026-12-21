import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellValidation
import Proofs.KzgFk20.ARMRootsPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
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
  saved8 : t.readReg64 .x27 = s.readReg64 .x27
  saved9 : t.readReg64 .x28 = s.readReg64 .x28

variable {root : Address} {s t v : State} {log : Log}

structure Generated {n : Nat} {root : Address} {s : State} (_j : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root s n)
    (log : Log) (t : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt root) s log t
  back : Back s t
  frame : ∀ p, ¬(Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea s).Contains p →
    ¬(Crypto.Kzg.RootsOfUnity.Qualified.ARM64.tableArea s n).Contains p →
    t.mem.cells p = s.mem.cells p
  values : RootsOfUnity.Prefix t.mem (s.readReg64 .x1) n n

variable {n : Nat}

theorem restore (j : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root s n)
    (run : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt root) (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.borrowedState root s n) log v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.FkReturned (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.borrowedState root s n) v n) :
    ∃ t, Generated j log t := by
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope root s n) run s rfl
  subst v
  have back : Back s t :=
    ⟨out.pc,out.stack,out.live,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,out.saved 7,out.saved 8,out.saved 9,out.saved 10,out.saved 11⟩
  refine ⟨_,path,back,fun p hf hr => frame p (fun hit => hit.elim hf hr),?_⟩
  have written : RootsOfUnity.Prefix (restrictMem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope root s n) t.mem)
      (s.readReg64 .x1) n n := out.written
  simpa only [RootsOfUnity.Prefix,Crypto.P256.ModAdd.RISCV64.readLimbs,
    Crypto.P256.ModAdd.ARM64.readLimbs,restricted_read64] using written

def rootBound (n : Nat) := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound n

theorem generate (j : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root s n) (k : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation root t n)
    (stack : s.sp = t.sp)
    (input : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v log, Generated j log u ∧ Generated k log v ∧ log.length ≤ rootBound n := by
  obtain ⟨_,_,log,bound,left,right,p,q⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.bounded_fk_roots
      j.borrowed k.borrowed stack input dest link
  obtain ⟨u,a⟩ := restore j left p
  obtain ⟨v,b⟩ := restore k right q
  exact ⟨u,v,log,a,b,bound⟩

#print axioms restore
#print axioms generate
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
