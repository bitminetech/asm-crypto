import Proofs.BlsPairingCheck.X86Serial
import Proofs.BlsPairingCheck.Protection

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline
open Crypto.BlsPairingCheck.Image
open Crypto.Keccak256 (byteLength)
open X86
open Crypto.X86_64 (Event platformState Environment byteView ReportedAccess savedReg)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

structure Call (base : Word) where
  cpu : Cpu
  xs : List Pair
  sc : BorrowScope
  protection : Protection (buffers cpu) (stack cpu) sc
  auth : Authority
  entry : Begin cpu auth
  input : Inputs cpu auth (buffers cpu) xs
  perm : ScopedAuthority sc auth
  placed : ImageBorrow cpu sc
  incoming : ∀ p, (⟨cpu.regs.get .rsp,8⟩ : Region).Contains p → sc.shared p
  pc : cpu.rip = base

variable {base : Word}

abbrev Call.Environment (p : Call base) := Crypto.X86_64.Environment p.sc

def Call.Run (p : Call base) (env : p.Environment) (e : List Event) (out : Cpu) : Prop :=
  ScheduledPath p.cpu p.auth env 0 p.cpu e out

def Allowed (sc : BorrowScope) (es : List Event) :=
  ∀ e ∈ es, CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2)

structure Call.Result (p : Call base) (out : Cpu) : Prop where
  published : Published (buffers p.cpu) (stack p.cpu) p.sc (memory p.cpu) (memory out) p.xs
  returned : out.rip = p.cpu.mem.readSize .q (p.cpu.regs.get .rsp)
  live : out.ms = none
  top : out.regs.get .rsp = p.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = p.cpu.regs.get (savedReg i)
  platform : platformState out = platformState p.cpu

noncomputable def Call.bound (p : Call base) := instructionBound (buffers p.cpu).count

def Call.Same (p q : Call base) : Prop := SamePublic p.cpu q.cpu ∧ p.xs = q.xs

theorem Call.realize (p : Call base) (env : p.Environment) {s : Cpu} {e : List Event}
    (run : Path p.cpu p.auth p.cpu e s) (value : Outcome p.cpu s p.xs) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Allowed p.sc e := by
  obtain ⟨m,walk,cells⟩ := run.scheduled env p.perm p.placed 0 p.cpu.mem (.refl _ _)
  refine ⟨{s with mem := m},walk,⟨?_,value.link,value.live,value.stack,value.saved,
    run.platform⟩,run.rights p.perm⟩
  apply p.protection.publish p.entry.access.frame p.input.data.input value.value value.frame
  intro q held
  simp only [memory,BlsMillerLoop.X86_64.memory,byteView,Arm64.Memory.ofFn,cells q held]

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.sc e ∧ Allowed q.sc e := by
  have input := q.input
  rw [← same.2] at input
  obtain ⟨u,v,e,n,first,last,left,right⟩ := serial p.entry q.entry same.1 p.input input
  rw [same.2] at right
  obtain ⟨o,run,res,access⟩ := p.realize x first left
  obtain ⟨t,path,ok,held⟩ := q.realize y last right
  exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsPairingCheck.X86_64
