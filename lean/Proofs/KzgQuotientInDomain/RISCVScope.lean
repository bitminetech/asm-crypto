import Proofs.KzgQuotientInDomain.RISCVSailTransfer
import Proofs.KzgQuotientInDomain.RISCVFlags
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Domain.Qualified.RISCV64 (scope)

set_option maxRecDepth 22000
set_option maxHeartbeats 600000

abbrev Events := List (List Access)
noncomputable abbrev restrictedCPU := Crypto.BlsFp6Mul.RISCV64.view

def sc (s : CPU) : BorrowScope where
  shared p := codeBytes s p ∨ (request s).shared p ∨ (Context.mk s).imageCell p ∨
    (⟨(Context.mk s).count,8⟩ : Region).Contains p ∨
    (BatchInverse.RISCV64.Inversion.exponent (Context.mk s).inv).Contains p ∨
    (Crypto.Kzg.FrPow.RISCV64.linkedOne (BatchInverse.RISCV64.Inversion.powerAt (Context.mk s).inv)).Contains p ∨
    (Crypto.Kzg.FrPow.RISCV64.modulusArea (BatchInverse.RISCV64.Inversion.powerAt (Context.mk s).inv)).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s).writable p

structure Resources (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  inputs : Inputs c
  link : Link c

structure Caller (base : Addr) where
  cpu : CPU
  machine : Machine
  entry : cpu.pc = base
  resources : Resources ⟨restrictedCPU (sc cpu) cpu⟩
  separate : ∀ p, (sc cpu).exclusive p → ¬(sc cpu).shared p
  code : Loaded (images cpu.pc) cpu.mem
  place : ∀ r : Piece, ChunkCodePlacement ((images cpu.pc).bytes r) ((images cpu.pc).address r) cpu.mem
  ram : ∀ p, (sc cpu).protected p → RAMWindow p 1
  board : ScalarBoard machine
  state : StateAgrees machine cpu
  image : DomainImage ⟨cpu⟩
  domainPlace : ChunkCodePlacement Domain.Qualified.riscvInstructions (Context.mk cpu).domain cpu.mem
  reversalPlace : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions
    (Domain.Qualified.RISCV64.reversalBase (Context.mk cpu).domain) cpu.mem
  rootsPlace : ∀ r : RootsOfUnity.Qualified.RISCV64.Routine,
    ChunkCodePlacement r.bytes (r.address (Domain.Qualified.RISCV64.rootsBase (Context.mk cpu).domain)) cpu.mem

variable {base : Addr}

structure Caller.Environment (c : Caller base) where
  schedule : MemorySchedule (sc c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc c.cpu) (event tick state)

noncomputable def Caller.ctx (c : Caller base) : Context := ⟨restrictedCPU (sc c.cpu) c.cpu⟩

theorem Caller.dispatch (c : Caller base) : Dispatched c.ctx (callee c.ctx) :=
  c.resources.ready.dispatch c.resources.live

theorem Caller.held (c : Caller base) (p : Addr) (hp : codeBytes c.cpu p) :
    (sc c.cpu).protected p := .inl (.inl hp)

theorem Caller.own (c : Caller base) (p : Addr)
    (hp : (scope c.ctx.domain (callee c.ctx)).exclusive p) : (sc c.cpu).exclusive p :=
  Or.imp (c.dispatch.frame_in p) (c.dispatch.table_in p) hp

theorem Caller.cover (c : Caller base) (p : Addr)
    (hp : (scope c.ctx.domain (callee c.ctx)).protected p) : (sc c.cpu).protected p := by
  rcases hp with hp | hp
  · change Domain.Qualified.RISCV64.fixedRegion (Context.mk c.cpu).domain (callee c.ctx) p at hp
    rw [fixed_eq] at hp
    exact .inl (.inr (.inr (.inl hp)))
  exact .inr (c.own p hp)

theorem owned_cells (scope : BorrowScope) (s : CPU) (p : Addr)
    (owned : scope.exclusive p) : (restrictedCPU scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

def Allowed (c : Caller base) (es : Events) :=
  ∀ i ∈ es, ∀ op ∈ i, CallAccess (sc c.cpu) (memoryEvent op)

structure Entry (c : Caller base) (env : c.Environment) (m : Machine) (mem : Arm64.Memory) : Prop where
  run : SailRun c.cpu.pc env.schedule 0 c.machine c.cpu (preludeTrace c.ctx) m {(callee c.ctx) with mem := mem}
  allowed : Allowed c (preludeTrace c.ctx)
  view : StateAgrees m {(callee c.ctx) with mem := mem}
  system : SystemRegistersAgree c.machine m
  regs : ∀ i, i = 3#5 ∨ i = 4#5 → (callee c.ctx).reg i = c.cpu.reg i
  shared : ∀ p, (sc c.cpu).shared p → mem.cells p = c.cpu.mem.cells p
  owned : ∀ p, (sc c.cpu).exclusive p → mem.cells p = (callee c.ctx).mem.cells p

theorem Caller.enter (c : Caller base) (env : c.Environment) : ∃ m mem, Entry c env m mem := by
  have run := c.dispatch.path
  have rights := run.borrowed_accesses (restricted_scope (sc c.cpu) c.cpu.mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay (scope := sc c.cpu) run c.cpu rfl
  obtain ⟨out,path,same⟩ := p.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => c.held _ ⟨i,j,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system c.cpu path c.code
    c.place c.held c.ram rights c.board c.state
  have outEq : {(callee c.ctx) with mem := out.mem} = out := by
    rw [eq]
    change ({pc := serial.pc,regs := serial.regs,mem := out.mem} : CPU) = out
    rw [same.pc,same.registers]
  refine ⟨fin,out.mem,by rw [outEq];exact sail,rights,by rw [outEq];exact v,sys,?_,?_,?_⟩
  · intro i hi
    rw [eq]
    exact replay_platform c.cpu c.cpu serial p c.code i hi
  · intro p hp
    exact (same.memory p (.inl hp)).symm.trans (frame p (fun hit => c.separate p hit hp))
  · intro p hp
    rw [eq]
    exact (same.memory p (.inr hp)).symm.trans (owned_cells _ serial p hp).symm

end Crypto.Kzg.QuotientInDomain.RISCV64
