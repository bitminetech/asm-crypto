import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCellValidation
import Proofs.KzgFk20.RISCVRootsPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

abbrev Log := List (List Access)

structure Back (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  saved0 : t.reg 9 = s.reg 9
  saved1 : t.reg 18 = s.reg 18
  saved2 : t.reg 19 = s.reg 19
  saved3 : t.reg 20 = s.reg 20
  saved4 : t.reg 21 = s.reg 21
  saved5 : t.reg 22 = s.reg 22
  saved6 : t.reg 23 = s.reg 23
  saved7 : t.reg 24 = s.reg 24
  saved8 : t.reg 25 = s.reg 25
  saved9 : t.reg 26 = s.reg 26

variable {root : Address} {s t v : CPU} {log : Log}

structure Generated {n : Nat} {root : Address} {s : CPU} (_j : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Invocation root s n)
    (log : Log) (t : CPU) : Prop where
  path : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedReplay root s log t
  back : Back s t
  frame : ∀ p, ¬(Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stackArea s).Contains p →
    ¬(Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.tableArea s n).Contains p →
    t.mem.cells p = s.mem.cells p
  values : RootsOfUnity.Prefix t.mem (s.reg 11) n n

variable {n : Nat}

theorem restore (j : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Invocation root s n)
    (run : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedReplay root (Crypto.BlsFp6Mul.RISCV64.view (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope root s n) s) log v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Returned root (Crypto.BlsFp6Mul.RISCV64.view (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope root s n) s) v n) :
    ∃ t, Generated j log t := by
  obtain ⟨t,path,seen,frame⟩ := run.restore (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope root s n) s rfl
  subst v
  have back : Back s t :=
    ⟨out.pc,out.stack,out.saved 2,out.saved 3,out.saved 4,out.saved 5,out.saved 6,out.saved 7,out.saved 8,out.saved 9,out.saved 10,out.saved 11⟩
  refine ⟨_,path,back,fun p hf hr => frame p (fun hit => hit.elim hf hr),?_⟩
  have written : RootsOfUnity.Prefix (restrictMem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scope root s n) t.mem)
      (s.reg 11) n n := out.written
  simpa only [RootsOfUnity.Prefix,Crypto.P256.ModAdd.RISCV64.readLimbs,
    Crypto.P256.ModAdd.ARM64.readLimbs,restricted_read64] using written

def rootBound (n : Nat) := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound n

theorem generate (j : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Invocation root s n) (k : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Invocation root t n)
    (stack : s.reg 2 = t.reg 2)
    (input : s.reg 10 = t.reg 10)
    (dest : s.reg 11 = t.reg 11) :
    ∃ u v log, Generated j log u ∧ Generated k log v ∧ log.length ≤ rootBound n := by
  obtain ⟨_,_,log,bound,left,right,p,q⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.bounded_roots
      j.borrowed k.borrowed stack input dest
  obtain ⟨u,a⟩ := restore j left p
  obtain ⟨v,b⟩ := restore k right q
  exact ⟨u,v,log,a,b,bound⟩

#print axioms restore
#print axioms generate
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
