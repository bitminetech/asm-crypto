import Proofs.BlsClearCofactor.RISCVRetirement
import Proofs.KzgFft.RISCVPlatform
import Proofs.KzgFft.RISCVSailTransfer
import Proofs.KzgFft.RISCVAmbient

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.Kzg.Fft.RISCV64.Linked (Loaded Replay restore_replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

abbrev Events := List (List Access)
noncomputable abbrev restrictedCPU := Crypto.BlsFp6Mul.RISCV64.view

open Crypto.Kzg.BatchInverse (words residue words_same)

def sc (s : CPU) (k : Nat) (inverse : Bool) : BorrowScope where
  shared p := codeBytes s p ∨ (request s k inverse).shared p ∨
    (strideRegion ⟨s,k,inverse⟩).Contains p ∨ (pool ⟨s,k,inverse⟩).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s k inverse).state.Contains p

structure Call (base : Addr) where
  cpu : CPU
  k : Nat
  inverse : Bool
  machine : Machine
  entry : cpu.pc = base
  resources : Admission ⟨restrictedCPU (sc cpu k inverse) cpu,k,inverse⟩
  separate : ∀ p, (sc cpu k inverse).exclusive p → ¬(sc cpu k inverse).shared p
  code : Loaded (images cpu.pc) cpu.mem
  place : ∀ r : Piece, ChunkCodePlacement ((images cpu.pc).bytes r) ((images cpu.pc).address r) cpu.mem
  ram : ∀ p, (sc cpu k inverse).protected p → RAMWindow p 1
  board : ScalarBoard machine
  state : StateAgrees machine cpu

variable {base : Addr}

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule (sc c.cpu c.k c.inverse).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc c.cpu c.k c.inverse) (event tick state)

noncomputable def Call.localCPU (c : Call base) := restrictedCPU (sc c.cpu c.k c.inverse) c.cpu

open Crypto.BlsClearCofactor.RISCV64 (Retirement)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op)

/-- Project every decoded instruction to the shared single-step Sail schedule. -/
theorem SailRun.retirement {pc : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick m s es n t} (path : SailRun pc env tick m s es n t) :
    Retirement env tick m s es n t := by
  induction path with
  | nil => exact .nil ..
  | @cons tick m next final s out op ast events r _ decoded proj step _ ih =>
    refine .cons step (.inl ⟨Op,project r,Op.width,Op.step,Op.accesses,?_⟩) ih
    exact .cons (op := op) decoded proj step (.nil ..)

def Execution (c : Call base) (env : c.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ final, SailRun c.cpu.pc env.schedule 0 c.machine c.cpu events final out ∧
    Retirement env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

structure ScheduledResult (c : Call base) (out : CPU) : Prop extends Result ⟨c.cpu,c.k,c.inverse⟩ out where
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (sc c.cpu c.k c.inverse).protected p → ¬(sc c.cpu c.k c.inverse).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem view_owned_cells (scope : BorrowScope) (s : CPU) (p : Addr)
    (owned : scope.exclusive p) : (restrictedCPU scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem request_eq {base : Addr} (c : Call base) :
    request c.localCPU c.k c.inverse = request c.cpu c.k c.inverse := by
  simp only [request,Call.localCPU,restrictedCPU,view_register]

private theorem inputs_eq {base : Addr} (c : Call base) (r : Request) :
    r.answer c.localCPU.mem = r.answer c.cpu.mem := by
  suffices h : ∀ a i n, words a c.localCPU.mem i n = words a c.cpu.mem i n by
    simp only [Request.answer,h]
  intro a i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue, readLimbs, Call.localCPU, restrictedCPU, view_mem, restricted_read64]

private theorem realize (c : Call base) (env : c.Environment) {u : CPU} {e : Events}
    (run : Replay (images c.cpu.pc) c.localCPU e u) (result : Result ⟨c.localCPU,c.k,c.inverse⟩ u) :
    ∃ out, Execution c env e out ∧ ScheduledResult c out ∧
      ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc c.cpu c.k c.inverse) (memoryEvent op) := by
  have rights := run.borrowed_accesses (restricted_scope (sc c.cpu c.k c.inverse) c.cpu.mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay run c.cpu rfl
  have held : ∀ x, codeBytes c.cpu x → (sc c.cpu c.k c.inverse).protected x := fun _ h => .inl (.inl h)
  obtain ⟨out,path,same⟩ := p.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system c.cpu path c.code
    c.place held c.ram rights c.board c.state
  have reg (i) : out.reg i = serial.reg i := by rw [CPU.reg,← same.registers];rfl
  have platform (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = c.cpu.reg i :=
    (reg i).trans (replay_platform c.cpu c.cpu serial p c.code i hi)
  rw [eq] at result
  refine ⟨out,⟨fin,sail,sail.retirement,v,sys⟩,⟨⟨?_,(reg _).trans result.status,same.pc.symm.trans result.pc,
    (reg _).trans result.stack,fun i => (reg _).trans (result.saved i)⟩,
    platform _ (.inl rfl),platform _ (.inr rfl),fun x h off =>
      (same.memory x h).symm.trans (frame x off)⟩,rights⟩
  have valid : (request c.localCPU c.k c.inverse).Valid := c.resources.ready.layout.valid
  rw [request_eq] at valid
  have original := result.output
  change words (request c.localCPU c.k c.inverse).state (restrictedCPU (sc c.cpu c.k c.inverse) serial).mem 0 (request c.localCPU c.k c.inverse).n =
      (request c.localCPU c.k c.inverse).answer c.localCPU.mem at original
  rw [request_eq,inputs_eq] at original
  refine Eq.trans (words_same valid.state 0 _ (by simp [Request.state]) ?_) original
  intro j _ hj x hit
  have h : (sc c.cpu c.k c.inverse).exclusive x := .inr (valid.dataSlot (by simpa using hj) x hit)
  exact (same.memory x (.inr h)).symm.trans (view_owned_cells _ serial x h).symm

def SameCaller (a b : Call base) :=
  Public ⟨a.cpu,a.k,a.inverse⟩ ⟨b.cpu,b.k,b.inverse⟩

theorem complete_pair {a b : Call base} (ea : a.Environment) (eb : b.Environment)
    (same : SameCaller a b) :
    ∃ e x y, Execution a ea e x ∧ Execution b eb e y ∧ e.length ≤ instructionBound a.k ∧
      ScheduledResult a x ∧ ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc a.cpu a.k a.inverse) (memoryEvent op) := by
  have pub : Public ⟨a.localCPU,a.k,a.inverse⟩ ⟨b.localCPU,b.k,b.inverse⟩ :=
    ⟨same.base,same.stack,(request_eq a).trans (same.req.trans (request_eq b).symm)⟩
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.resources b.resources
  obtain ⟨outA,left,value,rights⟩ := realize a ea x f
  obtain ⟨outB,right,_⟩ := realize b eb y g
  exact ⟨e,outA,outB,left,right,n,value,rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => sc c.cpu c.k c.inverse
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := ScheduledResult
  stepBound := fun c => instructionBound c.k
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_fft

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨e,out,_,native,_,bound,result,rights⟩ :=
      complete_pair env env ⟨rfl,rfl,rfl⟩
    refine ⟨out,e,native,bound,result,?_⟩
    intro observed hit access present
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp present
    exact rights observed hit a found
  · intro base a b ea eb same profile
    obtain ⟨e,x,y,left,right,_⟩ := complete_pair ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal

end kzg_fft
end Crypto.Kzg.Fft.RISCV64
