import Proofs.KzgRecoverCellsAndKzgProofs.X86CellValidation
import Proofs.KzgFk20.X86RootsPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

abbrev Log := List Crypto.X86_64.Event

structure Back (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved0 : t.regs.get .rbx = s.regs.get .rbx
  saved1 : t.regs.get .rbp = s.regs.get .rbp
  saved2 : t.regs.get .r12 = s.regs.get .r12
  saved3 : t.regs.get .r13 = s.regs.get .r13
  saved4 : t.regs.get .r14 = s.regs.get .r14
  saved5 : t.regs.get .r15 = s.regs.get .r15

variable {root : Address} {s t v : Cpu} {log : Log}

structure Generated {n : Nat} {root : Address} {s : Cpu} (j : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation root s n)
    (log : Log) (t : Cpu) : Prop where
  path : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedReplay root j.borrowed.authority s log t
  back : Back s t
  frame : ∀ p, ¬(Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stackArea s).Contains p →
    ¬(Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableArea s n).Contains p →
    (byteView t.mem).cells p = (byteView s.mem).cells p
  values : RootsOfUnity.Prefix (byteView t.mem) (s.regs.get .rsi) n n

variable {n : Nat}

theorem restore (j : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation root s n)
    (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedReplay root j.borrowed.authority s log v)
    (out : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Returned j.borrowed v) :
    ∃ t, Generated j log t := by
  have frame (p) (no : ¬(Crypto.Kzg.RootsOfUnity.Qualified.X86_64.scope root s n).exclusive p) :=
    Evaluate.X86_64.same_cells (run.keeps_unwritable p (fun h => no h.2))
  have back : Back s v :=
    ⟨out.pc,out.stack,out.live,out.saved 0,out.saved 1,out.saved 2,out.saved 3,out.saved 4,out.saved 5⟩
  refine ⟨_,run,back,fun p hf hr => frame p (fun hit => hit.elim hf hr),?_⟩
  exact out.written

def rootBound (n : Nat) := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.stepBound n

theorem generate (j : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation root s n) (k : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation root t n)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi)
    (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ u v log, Generated j log u ∧ Generated k log v ∧ log.length ≤ rootBound n := by
  obtain ⟨_,_,log,bound,left,right,p,q⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.bounded_roots
      j.borrowed k.borrowed stack input dest
  obtain ⟨u,a⟩ := restore j left p
  obtain ⟨v,b⟩ := restore k right q
  exact ⟨u,v,log,a,b,bound⟩

#print axioms restore
#print axioms generate
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
