import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionBack

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {s t u v : CPU} {log xs : Log}

attribute [local irreducible] args launch

structure First (c : Context) (s : CPU) where
  ready : Ready c .roots s
  call : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Invocation
    (target c .roots) (launch c .roots s) 8192

structure Natural {c : Context} {s : CPU} (j : First c s) (xs log : Log) (t : CPU) : Prop where
  path : Path c s xs (launch c .roots s)
  count : xs.length ≤ 6
  body : Generated j.call log t
  bound : log.length ≤ rootBound

variable {j : First c s}

theorem Natural.back (h : Natural j xs log t) :
    t.pc = c.base + 772#64 ∧ Arrays.Keep s t :=
  j.ready.returned h.body.back

theorem Natural.prefix (h : Natural j xs log t) :
    RootsOfUnity.Prefix t.mem (s.reg 22) 8192 8192 := by
  have dest : (launch c .roots s).reg 11 = s.reg 22 := j.ready.fields.2.2.1
  rw [← dest]
  exact h.body.values

theorem First.pair (a : First c s) (b : First c u) (sp : s.reg 2 = u.reg 2)
    (work : s.reg 22 = u.reg 22) :
    ∃ xs log t v, Natural a xs log t ∧ Natural b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready
  obtain ⟨stack,input,dest,_,_⟩ := a.ready.public b.ready sp work
  obtain ⟨t,v,log,left,right,bound⟩ := generate a.call b.call stack input dest
  exact ⟨xs,log,t,v,⟨path,count,left,bound⟩,⟨other,count,right,bound⟩⟩

structure Second (c : Context) (s : CPU) where
  ready : Ready c .reverse s
  call : Crypto.KzgBitReversal.RISCV64.Invocation (target c .reverse)
  machine : call.cpu = launch c .reverse s
  bits : call.bits = 13
  stride : call.stride = 32

structure Reversal {c : Context} {s : CPU} (k : Second c s) (xs log : Log) (t : CPU) : Prop where
  path : Path c s xs (launch c .reverse s)
  count : xs.length ≤ 6
  body : Reordered k.call log t
  bound : log.length ≤ reverseBound

variable {k : Second c s}

theorem Reversal.back (h : Reversal k xs log t) :
    t.pc = c.base + 794#64 ∧ Arrays.Keep s t := by
  have ret := h.body.back
  rw [k.machine] at ret
  exact k.ready.returned ret

theorem Second.pair (a : Second c s) (b : Second c u) (sp : s.reg 2 = u.reg 2)
    (work : s.reg 22 = u.reg 22) :
    ∃ xs log t v, Reversal a xs log t ∧ Reversal b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready
  have same := a.ready.public b.ready sp work
  rw [← a.machine,← b.machine] at same
  obtain ⟨_,state,len,link,width⟩ := same
  obtain ⟨t,v,log,left,right,bound⟩ := reverse_pair a.call b.call a.bits a.stride b.bits b.stride
    state len (width rfl) link
  exact ⟨xs,log,t,v,⟨path,count,left,bound⟩,⟨other,count,right,bound⟩⟩

#print axioms Natural.back
#print axioms Natural.prefix
#print axioms First.pair
#print axioms Reversal.back
#print axioms Second.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Expansion
