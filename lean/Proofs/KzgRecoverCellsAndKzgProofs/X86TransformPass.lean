import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformBack

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

variable {c : Context} {s t u v : Cpu} {log xs : Log}

attribute [local irreducible] args launch

inductive Phase where
  | full | small

def Phase.step : Phase → Step
  | .full => .roots
  | .small => .reduced

def Phase.size : Phase → Nat
  | .full => 8192
  | .small => 128

def Phase.delta : Phase → Address
  | .full => 524288#64
  | .small => 1572864#64

def Phase.after : Phase → Address
  | .full => 256#64
  | .small => 370#64

variable {p : Phase}

abbrev RootCall (p : Phase) (c : Context) (s : Cpu) :=
  Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Invocation (target c p.step) (launch c p.step s) p.size

structure First (p : Phase) (c : Context) (s : Cpu) : Prop where
  ready : Ready c p.step s
  entered : ∃ j : RootCall p c s, j.authority = c.auth

noncomputable def First.call (j : First p c s) : RootCall p c s := j.entered.choose

theorem First.auth (j : First p c s) : j.call.authority = c.auth := j.entered.choose_spec

structure Natural {p : Phase} {c : Context} {s : Cpu} (j : First p c s) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (launch c p.step s)
  count : xs.length ≤ 4
  body : Generated j.call log t
  bound : log.length ≤ rootBound p.size

variable {j : First p c s}

theorem Natural.back (h : Natural j xs log t) :
    t.rip = c.base + p.after ∧ Keep s t :=
  by cases p <;> exact j.ready.returned h.body.back

theorem Natural.prefix (h : Natural j xs log t) :
    RootsOfUnity.Prefix (byteView t.mem) (s.regs.get .r13 + p.delta) p.size p.size := by
  have dest : (launch c p.step s).regs.get .rsi = s.regs.get .r13 + p.delta := by
    cases p <;> exact j.ready.fields.2.2.1
  rw [← dest]
  exact h.body.values

theorem First.pair (a : First p c s) (b : First p c u) (sp : s.regs.get .rsp = u.regs.get .rsp)
    (work : s.regs.get .r13 = u.regs.get .r13) :
    ∃ xs log t v, Natural a xs log t ∧ Natural b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready sp
  obtain ⟨stack,input,dest,_,_⟩ := a.ready.public b.ready sp work
  obtain ⟨t,v,log,left,right,bound⟩ := generate a.call b.call stack input dest
  exact ⟨xs,log,t,v,⟨path,count,left,bound⟩,⟨other,count,right,bound⟩⟩

structure Second (c : Context) (s : Cpu) where
  ready : Ready c .reverse s
  call : Crypto.KzgBitReversal.X86_64.Invocation (target c .reverse)
  machine : call.cpu = launch c .reverse s
  bits : call.bits = 13
  stride : call.stride = 32
  auth : call.authority = c.auth

structure Reversal {c : Context} {s : Cpu} (k : Second c s) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (launch c .reverse s)
  count : xs.length ≤ 4
  body : Reordered k.call log t
  bound : log.length ≤ reverseBound

variable {k : Second c s}

theorem Reversal.back (h : Reversal k xs log t) :
    t.rip = c.base + 348#64 ∧ Keep s t := by
  have ret := h.body.back
  rw [k.machine] at ret
  exact k.ready.returned ret

theorem Second.pair (a : Second c s) (b : Second c u) (sp : s.regs.get .rsp = u.regs.get .rsp)
    (work : s.regs.get .r13 = u.regs.get .r13) :
    ∃ xs log t v, Reversal a xs log t ∧ Reversal b xs log v := by
  obtain ⟨xs,path,other,count⟩ := a.ready.paired b.ready sp
  have same := a.ready.public b.ready sp work
  rw [← a.machine,← b.machine] at same
  obtain ⟨stack,state,len,_,width⟩ := same
  obtain ⟨t,v,log,left,right,bound⟩ := reverse_pair a.call b.call a.bits a.stride b.bits b.stride
    stack state len (width rfl)
  exact ⟨xs,log,t,v,⟨path,count,left,bound⟩,⟨other,count,right,bound⟩⟩

#print axioms Natural.back
#print axioms Natural.prefix
#print axioms First.pair
#print axioms Reversal.back
#print axioms Second.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
