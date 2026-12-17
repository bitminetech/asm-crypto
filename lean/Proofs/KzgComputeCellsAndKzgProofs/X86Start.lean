import Proofs.KzgComputeCellsAndKzgProofs.X86Move
import Proofs.KzgComputeCellsAndKzgProofs.X86Stable
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.FrInverse.X86_64 (framed)
open Crypto.ChaCha20.X86_64 (execute)

variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

def opening (s : Cpu) : Trace := observations (enterCode ++ [capacityBranch]) s

structure Entered (c : Invocation rom profile base s size) (env : Environment c) (u : Cpu) : Prop where
  run : Step (c := c) env 0 s (opening s) u
  idle : Idle c u
  same : OutputSame c u
  resume : Resume s s u
  site : u.rip = base + (if size < required then 138#64 else 52#64)
  setup : u.regs.get .rbx = s.regs.get .rdi
  input : u.regs.get .rbp = s.regs.get .rsi
  work : u.regs.get .r12 = s.regs.get .rdx
  output : u.regs.get .r13 = s.regs.get .rcx
  proofs : u.regs.get .r14 = s.regs.get .r8

theorem Invocation.starting (c : Invocation rom profile base s size) (env : Environment c) :
    ∃ out, Entered c env out := by
  let u := execute (enterCode ++ [capacityBranch]) s

  obtain ⟨m,path,cells⟩ := move c env 0 c.first
  obtain ⟨site,sp,ok,mem,setup,arg,work,dest,proofs⟩ := c.start
  have eq (p : Address) (hit : (scope rom profile base s size).protected p) :
      m.read p = (framed s).mem.read p := (cells p hit).trans (congrArg (·.read p) mem)
  refine ⟨{u with mem := m},path,⟨?_⟩,?_,⟨sp,ok,path.platform⟩,site,setup,arg,work,dest,proofs⟩

  · exact ⟨fun p hit => (eq p (.inl hit)).trans
      (c.outside (fun st => c.mapping.apart p hit (.inl st))),
      fun p hit => eq p (.inr (.inl (c.local_inside p (saves_inside c p hit))))⟩
  · exact fun p hit => (eq p (.inr (.inr (.inr hit)))).trans
      (c.outside (fun st => hit.elim (fun h => c.mapping.stackOutput p ⟨st,h⟩) (fun h => c.mapping.stackProof p ⟨st,h⟩)))

#print axioms Invocation.starting

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
