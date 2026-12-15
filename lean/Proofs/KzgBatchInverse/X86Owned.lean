import Proofs.KzgBatchInverse.X86Platform

namespace Crypto.Kzg.BatchInverse.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (Wrapper multiplyAddress mulInstructions linkedOne)
open Crypto.Kzg.FrInverse.Qualified (x86Prefix)

def codeBytes (c : Context) (p : Val) :=
  (∃ j < byteLength (instructions c.adx), p = c.base + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength x86Prefix, p = c.inv + BitVec.ofNat 64 j) ∨
  (∃ (r : Wrapper) (j : Nat), j < byteLength r.bytes ∧
    p = r.address (power c.adx c.base) + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength mulInstructions, p = multiplyAddress (power c.adx c.base) + BitVec.ofNat 64 j)

def Context.scope (c : Context) : BorrowScope where
  shared p := c.req.shared p ∨ codeBytes c p ∨ (Inversion.exponent c.inv).Contains p ∨
    c.one.Contains p ∨ (Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyAddress (Inversion.powerAt c.inv))).Contains p ∨
    (⟨c.entry.regs.get .rsp,8⟩ : Region).Contains p
  exclusive p := c.frame.area.Contains p ∨ c.req.dest.Contains p

theorem Context.held (c : Context) : CodeHeld c.adx c.base c.scope where
  main j hj := .inl (.inr (.inl (.inl ⟨j,hj,rfl⟩)))
  header j hj := .inl (.inr (.inl (.inr (.inl ⟨j,hj,rfl⟩))))
  pow r j hj := .inl (.inr (.inl (.inr (.inr (.inl ⟨r,j,hj,rfl⟩)))))
  mul j hj := .inl (.inr (.inl (.inr (.inr (.inr ⟨j,hj,rfl⟩)))))

structure Caller (base : Val) where
  ctx : Context
  pc : ctx.base = base
  resources : Resources ctx
  separate : ∀ p, ctx.scope.exclusive p → ¬ctx.scope.shared p
  rights : ScopedAuthority ctx.scope ctx.auth

variable {base : Val}

def Caller.Environment (c : Caller base) := Crypto.X86_64.Environment c.ctx.scope

def SameCaller (a b : Caller base) := Public a.ctx b.ctx ∧
  a.ctx.req.inputs (view a.ctx.entry) = b.ctx.req.inputs (view b.ctx.entry)

structure CallerResult (c : Caller base) (out : Cpu) : Prop extends Result c.ctx.entry out where
  frame : ∀ p, c.ctx.scope.protected p → ¬ c.ctx.scope.exclusive p →
    out.mem.read p = c.ctx.entry.mem.read p

def Scheduled (c : Caller base) (env : c.Environment) (events : List Event) (out : Cpu) :=
  Schedule c.ctx.adx c.ctx.base c.ctx.auth env 0 c.ctx.entry events out ∧
    ∃ t, c.ctx.Path c.ctx.entry events t ∧ ∀ p, ¬ c.ctx.scope.exclusive p →
      t.mem.read p = c.ctx.entry.mem.read p

theorem realize (c : Caller base) (env : c.Environment) {s : Cpu} {es : List Event}
    (path : c.ctx.Path c.ctx.entry es s) (result : Result c.ctx.entry s) :
    ∃ out, Scheduled c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess c.ctx.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m,walk,held⟩ := path.scheduled env c.rights c.ctx.held 0 c.ctx.entry.mem (fun _ _ => rfl)
  have initial : ({c.ctx.entry with mem := c.ctx.entry.mem} : Cpu) = c.ctx.entry := by
    generalize c.ctx.entry = x
    cases x; rfl
  rw [initial] at walk
  have frozen p (outside : ¬ c.ctx.scope.exclusive p) :=
    path.keeps_unwritable p (fun w => outside (c.rights.write p w))
  exact ⟨_,⟨walk,s,path,frozen⟩,⟨Result.restore c.ctx s m result
    (fun p hp => (held p (.inr (.inr hp))).symm) c.resources.ready.layout.valid,
    fun p hp off => (held p hp).trans (frozen p off)⟩,path.borrowed_accesses c.rights⟩

end Crypto.Kzg.BatchInverse.X86_64
