import Proofs.KzgProofImpl.Original
import Proofs.KzgProofImpl.RISCVLocal
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (List Access)}
variable {j : Session c} {j' : Session d}

open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.RISCV64 (Addr MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Evaluate.RISCV64 (restrictedCPU)
structure Platform (c : Context) where
  rom : Addr → Prop
  cpu : CPU
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine cpu
  seen : c.entry = restrictedCPU (scope c rom) cpu
  separate : ∀ p, (scope c rom).exclusive p → ¬(scope c rom).shared p
  ram : ∀ p, (scope c rom).protected p → RAMWindow p 1
  code : Loaded (images c.base) cpu.mem
  place : ∀ r : Piece, ChunkCodePlacement ((images c.base).bytes r) ((images c.base).address r) cpu.mem
  held : ∀ p, codeBytes c.entry p → rom p


abbrev Platform.area (p : Platform c) := scope c p.rom
structure Ambient (p : Platform c) where
  schedule : MemorySchedule p.area.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ k u, EnvironmentAccess p.area (event k u)

def Platform.session (p : Platform c) (env : Ambient p) : Session c :=
  ⟨p.rom,p.cpu,p.machine,p.board,p.state,p.seen,env.schedule,env.event,env.permitted,
    p.separate,p.ram,p.code,p.place,p.held⟩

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


structure Outcome (a : Caller base) (t : CPU) : Prop where
  output : (request a.platform.cpu).Result a.setup a.platform.cpu.mem t.mem
  pc : t.pc = a.platform.cpu.reg 1#5
  stack : t.reg 2#5 = a.platform.cpu.reg 2#5
  saved : ∀ i : Fin 13, t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    a.platform.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  gp : t.reg 3#5 = a.platform.cpu.reg 3#5
  tp : t.reg 4#5 = a.platform.cpu.reg 4#5
  frame : ∀ p, a.platform.area.protected p → ¬a.platform.area.exclusive p →
    t.mem.cells p = a.platform.cpu.mem.cells p

open Crypto.BlsClearCofactor.RISCV64 (Retirement)
open Crypto.X25519.Invert.RISCV64 (Op)

/-- Project every decoded instruction to the shared single-step Sail schedule. -/
theorem SailRun.retirement {pc : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick m s es n t} (path : SailRun pc env tick m s es n t) :
    Retirement env tick m s es n t := by
  induction path with
  | nil => exact .nil ..
  | @cons tick m next final s out op ast events r _ decoded proj step _ ih =>
    refine .cons step (.inl ⟨Op,project r,Op.width,Op.step,Op.accesses,?_⟩) ih
    exact .cons (op := op) decoded proj step (.nil ..)

def Scheduled (a : Caller base) (env : a.Environment) (es : Events) (t : CPU) :=
  ∃ n, (∃ body tail m u, es = body ++ tail ∧ History (a.platform.session env) body m u ∧
    SailRun a.ctx.base env.schedule body.length m u tail n t ∧
    Retirement env.schedule body.length m u tail n t) ∧
    StateAgrees n t ∧ SystemRegistersAgree a.platform.machine n

theorem realize (a : Caller base) (env : a.Environment)
    (path : Finished (a.platform.session env) es u) (res : Result a.ctx a.setup u) :
    ∃ t, Scheduled a env es t ∧ Outcome a t ∧ Allowed (a.platform.session env) es := by
  obtain ⟨v,m,mem,r,body,tail,n,start,parts,prior,run⟩ := path
  have reg (i) : a.ctx.entry.reg i = a.platform.cpu.reg i := by rw [a.platform.seen];rfl
  refine ⟨{u with mem := mem},⟨m,⟨body,tail,n,start,parts,prior,run,run.retirement⟩,r.state,r.system⟩,
    ⟨?_,res.pc.trans (reg _),res.stack.trans (reg _),fun i => (res.saved i).trans (reg _),
    r.platform _ (.inl rfl),r.platform _ (.inr rfl),?_⟩,r.allowed⟩
  · have out := res.output.keep (k := mem) (a.ready env).initial.ready.layout.valid
      (fun p hp => r.held.owned p (.inr hp))
    have eq : a.ctx.req = request a.platform.cpu := by rw [Context.req,a.platform.seen];rfl
    rw [eq,view,a.platform.seen] at out
    exact Request.Result.original a.platform.area out
  · intro p hp no
    exact (r.held.agree.memory p hp).symm.trans (r.held.shared p (hp.resolve_right no))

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

end Crypto.Kzg.ProofImpl.RISCV64
