import Proofs.KzgProofImpl.Original
import Proofs.KzgProofImpl.X86Local
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (Event)}
variable {j : Session c} {j' : Session d}

open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.X86_64 (Environment ReportedAccess)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
structure Platform (c : Context) where
  rom : Val → Prop
  rights : ScopedAuthority (scope c rom) c.auth
  held : CodeHeld c.adx c.base (scope c rom)
  separate : ∀ p, (scope c rom).exclusive p → ¬(scope c rom).shared p


abbrev Platform.area (p : Platform c) := scope c p.rom
abbrev Ambient (p : Platform c) := Environment p.area

def Platform.session (p : Platform c) (env : Ambient p) : Session c :=
  ⟨p.rom,env,p.rights,p.held,p.separate⟩

/-- All scheduling choices are external. Admission checks only the fixed machine,
layout, public inputs, return site and linked read-only image. -/
structure Caller (base : Address) where
  ctx : Context
  pc : ctx.base = base
  platform : Platform ctx
  linearROM : Region → Prop
  setup : TrustedSetup
  ready : ∀ env : Ambient platform, Invocation linearROM (platform.session env) setup

variable {base : Address}

abbrev Caller.Environment (a : Caller base) := Ambient a.platform

def SameCaller (a b : Caller base) :=
  Public a.ctx b.ctx ∧ a.linearROM = b.linearROM ∧ point a.ctx = point b.ctx ∧
    a.ctx.req.eval.polynomial (view a.ctx.entry) = b.ctx.req.eval.polynomial (view b.ctx.entry)


structure Outcome (a : Caller base) (t : Cpu) : Prop extends Result a.ctx a.setup t where
  platform : abiPlatform t = abiPlatform a.ctx.entry
  frame : ∀ p, a.platform.area.protected p → ¬a.platform.area.exclusive p → t.mem.read p = a.ctx.entry.mem.read p

def Scheduled (a : Caller base) (env : a.Environment) := History (a.platform.session env)

theorem realize (a : Caller base) (env : a.Environment)
    (path : Progress (a.platform.session env) es u) (res : Result a.ctx a.setup u) :
    ∃ t, Scheduled a env es t ∧ Outcome a t ∧ Allowed (a.platform.session env) es := by
  obtain ⟨m,r⟩ := path
  refine ⟨{u with mem := m},r.path,⟨⟨?_,res.pc,res.stack,res.live,res.saved⟩,r.platform,?_⟩,r.allowed⟩
  · exact res.output.keep (a.ready env).initial.ready.layout.valid
      (fun p hp => Evaluate.X86_64.same_cells (r.held p (.inr (.inr hp))))
  · intro p hp no
    have cell := r.frame p (fun x => no (.inl x)) (fun x => no (.inr x))
    refine (r.held p hp).trans ?_
    simpa only [view,byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using cell

theorem scheduled_pair (a b : Caller base) (ea : a.Environment) (eb : b.Environment)
    (same : SameCaller a b) :
    ∃ u v es, Scheduled a ea es u ∧ Scheduled b eb es v ∧ es.length ≤ instructionBound a.ctx ∧
      Outcome a u ∧ Outcome b v ∧ Allowed (a.platform.session ea) es ∧ Allowed (b.platform.session eb) es := by
  have other := b.ready eb
  rw [← same.2.1] at other
  obtain ⟨_,_,e,x,y,n,l,r⟩ := local_pair same.1 (a.ready ea) other same.2.2.1 same.2.2.2
  obtain ⟨u,p,g,h⟩ := realize a ea x l
  obtain ⟨v,q,i,k⟩ := realize b eb y r
  exact ⟨u,v,e,p,q,n,g,i,h,k⟩

#print axioms scheduled_pair

end Crypto.Kzg.ProofImpl.X86_64
