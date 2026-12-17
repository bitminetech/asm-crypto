import Proofs.KzgG1Lincomb.X86Schedule
import Proofs.KzgG1Lincomb.Transport

namespace Crypto.Kzg.G1Lincomb.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

open Crypto.X86_64 (byteView)

theorem Result.restore (c : Context) (t : Cpu) (m : Mem)
    (h : Result c t)
    (held : ∀ p, c.req.writable p → t.mem.read p = m.read p)
    (v : c.req.Valid) : Result c {t with mem := m} := by
  refine ⟨Request.Result.transport v h.output ?_,?_,h.pc,h.stack,h.live,h.saved⟩
  · intro p hit
    simp only [view,byteView,Arm64.Memory.ofFn,held p (.inr hit)]
  · intro ne p hit
    have eq := h.rollback ne p hit
    simp only [view,byteView,Arm64.Memory.ofFn,held p hit] at eq ⊢
    exact eq

def scopeAt (c : Context) (rom : Rom) : BorrowScope where
  shared p := c.req.shared p ∨ (∃ a, rom a ∧ a.Contains p) ∨
    (⟨c.base,byteLength (instructions c.adx)⟩ : Region).Contains p ∨
    (⟨c.entry.regs.get .rsp,8⟩ : Region).Contains p
  exclusive p := c.frame.area.Contains p ∨ c.req.writable p

structure Caller (base : Val) where
  ctx : Context
  pc : ctx.base = base
  rom : Rom
  resources : Admission rom ctx
  held : CodeHeld ctx.adx ctx.base (scopeAt ctx rom)
  separate : ∀ p, (scopeAt ctx rom).exclusive p → ¬(scopeAt ctx rom).shared p
  rights : ScopedAuthority (scopeAt ctx rom) ctx.auth

variable {base : Val}

def Caller.Environment (c : Caller base) := Crypto.X86_64.Environment (scopeAt c.ctx c.rom)

def SameCaller (a b : Caller base) := Public a.ctx b.ctx ∧ a.rom = b.rom

structure CallerResult (c : Caller base) (out : Cpu) : Prop extends Result c.ctx out where
  platform : abiPlatform out = abiPlatform c.ctx.entry
  frame : ∀ p, (scopeAt c.ctx c.rom).protected p → ¬ (scopeAt c.ctx c.rom).exclusive p →
    out.mem.read p = c.ctx.entry.mem.read p

def Scheduled (c : Caller base) (env : c.Environment) (events : List Event) (out : Cpu) :=
  Schedule c.ctx.adx c.ctx.base c.ctx.auth env 0 c.ctx.entry events out ∧
    ∃ t, LocalPath c.ctx c.ctx.entry events t ∧ ∀ p, ¬ (scopeAt c.ctx c.rom).exclusive p →
      t.mem.read p = c.ctx.entry.mem.read p

theorem realize (c : Caller base) (env : c.Environment) {s : Cpu} {es : List Event}
    (path : LocalPath c.ctx c.ctx.entry es s) (result : Result c.ctx s) :
    ∃ out, Scheduled c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess (scopeAt c.ctx c.rom) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m,walk,held⟩ := path.scheduled env c.rights c.held 0 c.ctx.entry.mem (fun _ _ => rfl)
  have initial : ({c.ctx.entry with mem := c.ctx.entry.mem} : Cpu) = c.ctx.entry := by
    generalize c.ctx.entry = x
    cases x; rfl
  rw [initial] at walk
  have frozen p (outside : ¬ (scopeAt c.ctx c.rom).exclusive p) :=
    path.keeps_unwritable p (fun w => outside (c.rights.write p w))
  exact ⟨_,⟨walk,s,path,frozen⟩,⟨Result.restore c.ctx s m result
    (fun p hp => (held p (.inr (.inr hp))).symm) c.resources.ready.layout.valid,
    path.keeps_platform,fun p hp off => (held p hp).trans (frozen p off)⟩,path.borrowed_accesses c.rights⟩

open Crypto.HMACSHA256 (BorrowedNative)


def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun c => scopeAt c.ctx c.rom
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallerResult
  stepBound := fun c => instructionBound c.ctx.n
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_g1_lincomb

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨u,w,es,run,_,bound,result,_⟩ := local_pair (a:=c.ctx) (b:=c.ctx)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ c.resources c.resources
    obtain ⟨out,scheduled,valid,allowed⟩ := realize c env run result
    exact ⟨out,es,scheduled,bound,valid,fun e hit a member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨u,w,es,p,q,_,l,r⟩ := local_pair same.1 a.resources (same.2.symm ▸ b.resources)
    obtain ⟨outA,runA,_,_⟩ := realize a envA p l
    obtain ⟨outB,runB,_,_⟩ := realize b envB q r
    exact ⟨outA,outB,es,(es.map profile).sum,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal
end kzg_g1_lincomb
end Crypto.Kzg.G1Lincomb.X86_64
