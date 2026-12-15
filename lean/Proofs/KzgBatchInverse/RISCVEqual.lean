import Proofs.KzgBatchInverse.RISCVSailTransfer
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

abbrev Events := List (List Access)
noncomputable abbrev restrictedCPU := Crypto.BlsFp6Mul.RISCV64.view

def sc (s : CPU) : BorrowScope where
  shared p := codeBytes s p ∨ (request s).shared p ∨
    (Inversion.exponent (receiver s.pc .invert)).Contains p ∨
    (Crypto.Kzg.FrPow.RISCV64.linkedOne (Inversion.powerAt (receiver s.pc .invert))).Contains p ∨
    (Crypto.Kzg.FrPow.RISCV64.modulusArea (Inversion.powerAt (receiver s.pc .invert))).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s).dest.Contains p

structure Call (base : Addr) where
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

variable {base : Addr}

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule (sc c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc c.cpu) (event tick state)

noncomputable def Call.localCPU (c : Call base) := restrictedCPU (sc c.cpu) c.cpu

def Execution (c : Call base) (env : c.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ final, SailRun env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

structure ScheduledResult (c : Call base) (out : CPU) : Prop extends Result c.cpu out where
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (sc c.cpu).protected p → ¬(sc c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem view_owned_cells (scope : BorrowScope) (s : CPU) (p : Addr)
    (owned : scope.exclusive p) : (restrictedCPU scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem request_eq {base : Addr} (c : Call base) : request c.localCPU = request c.cpu := by
  simp only [request,Request.read,args,Call.localCPU,restrictedCPU,view_mem,view_register,restricted_read64]

private theorem inputs_eq {base : Addr} (c : Call base) (r : Request) :
    r.inputs c.localCPU.mem = r.inputs c.cpu.mem := by
  suffices ∀ i n, words r.source c.localCPU.mem i n = words r.source c.cpu.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue, readLimbs, Call.localCPU, restrictedCPU, view_mem, restricted_read64]

private theorem realize (c : Call base) (env : c.Environment) {u : CPU} {e : Events}
    (run : Replay (images c.cpu.pc) c.localCPU e u) (result : Result c.localCPU u) :
    ∃ out, Execution c env e out ∧ ScheduledResult c out ∧
      ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc c.cpu) (memoryEvent op) := by
  have rights := run.borrowed_accesses (restricted_scope (sc c.cpu) c.cpu.mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay run c.cpu rfl
  have held : ∀ x, codeBytes c.cpu x → (sc c.cpu).protected x := fun _ h => .inl (.inl h)
  obtain ⟨out,path,same⟩ := p.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system c.cpu path c.code
    c.place held c.ram rights c.board c.state
  have reg (i) : out.reg i = serial.reg i := by rw [CPU.reg,← same.registers];rfl
  have platform (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = c.cpu.reg i :=
    (reg i).trans (replay_platform c.cpu c.cpu serial p c.code i hi)
  rw [eq] at result
  refine ⟨out,⟨fin,sail,v,sys⟩,⟨⟨?_,(reg _).trans result.status,same.pc.symm.trans result.pc,
    (reg _).trans result.stack,fun i => (reg _).trans (result.saved i)⟩,
    platform _ (.inl rfl),platform _ (.inr rfl),fun x h off =>
      (same.memory x h).symm.trans (frame x off)⟩,rights⟩
  have valid : (request c.localCPU).Valid := c.resources.ready.layout.valid
  rw [request_eq] at valid
  have original := result.output
  change (request c.localCPU).outputs (restrictedCPU (sc c.cpu) serial).mem =
    reference ((request c.localCPU).inputs c.localCPU.mem) at original
  rw [request_eq,inputs_eq] at original
  refine Eq.trans (words_same valid.output 0 _ (by simp [Request.dest]) ?_) original
  intro j _ hj x hit
  have h : (sc c.cpu).exclusive x := .inr (valid.writes (by simpa using hj) x hit)
  exact (same.memory x (.inr h)).symm.trans (view_owned_cells _ serial x h).symm

def SameCaller (a b : Call base) :=
  Public ⟨a.cpu⟩ ⟨b.cpu⟩ ∧ (request a.cpu).inputs a.cpu.mem = (request b.cpu).inputs b.cpu.mem

theorem complete_pair {a b : Call base} (ea : a.Environment) (eb : b.Environment)
    (same : SameCaller a b) :
    ∃ e x y, Execution a ea e x ∧ Execution b eb e y ∧ e.length ≤ instructionBound (request a.cpu) ∧
      ScheduledResult a x ∧ ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc a.cpu) (memoryEvent op) := by
  have pub : Public ⟨a.localCPU⟩ ⟨b.localCPU⟩ :=
    ⟨same.1.base,same.1.stack,(request_eq a).trans (same.1.req.trans (request_eq b).symm)⟩
  have inputs : (request a.localCPU).inputs a.localCPU.mem = (request b.localCPU).inputs b.localCPU.mem := by
    rw [request_eq,request_eq,inputs_eq,inputs_eq]
    exact same.2
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.resources b.resources inputs
  obtain ⟨outA,left,value,rights⟩ := realize a ea x f
  obtain ⟨outB,right,_⟩ := realize b eb y g
  change e.length ≤ instructionBound (request a.localCPU) at n
  rw [request_eq] at n
  exact ⟨e,outA,outB,left,right,n,value,rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => sc c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := ScheduledResult
  stepBound := fun c => instructionBound (request c.cpu)
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_batch_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨e,out,_,native,_,bound,result,rights⟩ :=
      complete_pair env env ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    refine ⟨out,e,native,bound,result,?_⟩
    intro observed hit access present
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp present
    exact rights observed hit a found
  · intro base a b ea eb same profile
    obtain ⟨e,x,y,left,right,_⟩ := complete_pair ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal

end kzg_batch_inverse
end Crypto.Kzg.BatchInverse.RISCV64
