import Proofs.KzgG1Lincomb.Transport
import Proofs.BlsClearCofactor.RISCVRetirement
import Proofs.KzgG1Lincomb.RISCVLocal
import Proofs.KzgG1Lincomb.RISCVPlatform
import Proofs.KzgG1Lincomb.RISCVSailTransfer


namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


noncomputable abbrev restrictedCPU := Crypto.BlsFp6Mul.RISCV64.view

open Crypto.Kzg.BatchInverse (words residue words_same)

def sc (s : CPU) (n size : Nat) (rom : Rom) : BorrowScope where
  shared p := codeBytes s p ∨ (request s n size).shared p ∨
    (∃ a, rom a ∧ a.Contains p)
  exclusive p := (layoutAt s).area.Contains p ∨ (request s n size).writable p

structure Call (base : Addr) where
  cpu : CPU
  n : Nat
  size : Nat
  rom : Rom
  machine : Machine
  entry : cpu.pc = base
  resources : Admission rom ⟨restrictedCPU (sc cpu n size rom) cpu,n,size⟩
  separate : ∀ p, (sc cpu n size rom).exclusive p → ¬(sc cpu n size rom).shared p
  code : Loaded (images cpu) cpu.mem
  place : ∀ r : Piece, ChunkCodePlacement ((images cpu).bytes r) ((images cpu).address r) cpu.mem
  ram : ∀ p, (sc cpu n size rom).protected p → RAMWindow p 1
  board : ScalarBoard machine
  state : StateAgrees machine cpu

variable {base : Addr}

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule (sc c.cpu c.n c.size c.rom).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc c.cpu c.n c.size c.rom) (event tick state)

noncomputable def Call.localCPU (c : Call base) := restrictedCPU (sc c.cpu c.n c.size c.rom) c.cpu

open Crypto.BlsClearCofactor.RISCV64 (Retirement)
open Crypto.X25519.Invert.RISCV64 (Op)

/-- Project every decoded instruction to the shared single-step Sail schedule. -/
theorem SailRun.retirement {pc : CPU} {P : Addr → Prop} {env : MemorySchedule P}
    {tick m s es n t} (path : SailRun pc env tick m s es n t) :
    Retirement env tick m s es n t := by
  induction path with
  | nil => exact .nil ..
  | @cons tick m next final s out op ast events r _ decoded proj step _ ih =>
    refine .cons step (.inl ⟨Op,project r,Op.width,Op.step,Op.accesses,?_⟩) ih
    exact .cons (op := op) decoded proj step (.nil ..)

def Execution (c : Call base) (env : c.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ final, SailRun c.cpu env.schedule 0 c.machine c.cpu events final out ∧
    Retirement env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

structure ScheduledResult (c : Call base) (out : CPU) : Prop extends Result ⟨c.cpu,c.n,c.size⟩ out where
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (sc c.cpu c.n c.size c.rom).protected p → ¬(sc c.cpu c.n c.size c.rom).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem view_owned_cells (scope : BorrowScope) (s : CPU) (p : Addr)
    (owned : scope.exclusive p) : (restrictedCPU scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem request_eq {base : Addr} (c : Call base) :
    request c.localCPU c.n c.size = request c.cpu c.n c.size := by
  simp only [request,Call.localCPU,restrictedCPU,view_register]

private theorem scalar_view {base : Address} (c : Call base) (r : Request) :
    r.xs c.localCPU.mem = r.xs c.cpu.mem := by
  unfold Request.xs Crypto.Kzg.Fft.values
  simp only [Crypto.Kzg.Fft.cells,residue,readLimbs,Call.localCPU,restrictedCPU,view_mem,restricted_read64]

private theorem transfer_inputs {base : Address} (c : Call base) (r : Request) (m : Arm64.Memory)
    {code : BitVec 64} (original : r.Result c.localCPU.mem m code) : r.Result c.cpu.mem m code := by
  have pts : r.src c.localCPU.mem = r.src c.cpu.mem := by
    unfold Request.src
    simp only [Crypto.Kzg.G1Fft.cells,Call.localCPU,restrictedCPU,view_mem,Crypto.BlsG1Double.readPoint,
      Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]
  unfold Request.Result at original
  rw [pts,scalar_view] at original
  exact original

private theorem realize (c : Call base) (env : c.Environment) {u : CPU} {e : Events}
    (run : Replay (images c.cpu) c.localCPU e u) (result : Result ⟨c.localCPU,c.n,c.size⟩ u) :
    ∃ out, Execution c env e out ∧ ScheduledResult c out ∧
      ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc c.cpu c.n c.size c.rom) (memoryEvent op) := by
  have rights := run.borrowed_accesses (restricted_scope (sc c.cpu c.n c.size c.rom) c.cpu.mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay run c.cpu rfl
  have held : ∀ x, codeBytes c.cpu x → (sc c.cpu c.n c.size c.rom).protected x := fun _ h => .inl (.inl h)
  obtain ⟨out,path,same⟩ := p.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system c.cpu path c.code
    c.place held c.ram rights c.board c.state
  have reg (i) : out.reg i = serial.reg i := by rw [CPU.reg,← same.registers];rfl
  have platform (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = c.cpu.reg i :=
    (reg i).trans (replay_platform c.cpu c.cpu serial p c.code i hi)
  rw [eq] at result
  refine ⟨out,⟨fin,sail,sail.retirement,v,sys⟩,⟨⟨?_,?_,same.pc.symm.trans result.pc,
    (reg _).trans result.stack,fun i => (reg _).trans (result.saved i)⟩,
    platform _ (.inl rfl),platform _ (.inr rfl),fun x h off =>
      (same.memory x h).symm.trans (frame x off)⟩,rights⟩
  · have valid : (request c.localCPU c.n c.size).Valid := c.resources.ready.layout.valid
    rw [request_eq] at valid
    have original := result.output
    change (request c.localCPU c.n c.size).Result c.localCPU.mem (restrictedCPU (sc c.cpu c.n c.size c.rom) serial).mem (serial.reg 10#5) at original
    rw [request_eq] at original
    rw [reg 10#5]
    apply Request.Result.transport valid (transfer_inputs c _ _ original)
    intro x hit
    have h : (sc c.cpu c.n c.size c.rom).exclusive x := .inr (.inr hit)
    exact (same.memory x (.inr h)).symm.trans (view_owned_cells _ serial x h).symm
  · intro ne x hit
    have owned : (sc c.cpu c.n c.size c.rom).exclusive x := .inr hit
    rw [reg 10#5] at ne
    have keep := result.rollback ne x (by
      change (request c.localCPU c.n c.size).writable x
      rw [request_eq];exact hit)
    exact (same.memory x (.inr owned)).symm.trans ((view_owned_cells _ serial x owned).symm.trans
      (keep.trans (view_owned_cells _ c.cpu x owned)))

def SameCaller (a b : Call base) :=
  Public ⟨a.cpu,a.n,a.size⟩ ⟨b.cpu,b.n,b.size⟩ ∧ a.rom = b.rom

theorem complete_pair {a b : Call base} (ea : a.Environment) (eb : b.Environment)
    (same : SameCaller a b) :
    ∃ e x y, Execution a ea e x ∧ Execution b eb e y ∧ e.length ≤ instructionBound a.n ∧
      ScheduledResult a x ∧ ∀ i ∈ e, ∀ op ∈ i, CallAccess (sc a.cpu a.n a.size a.rom) (memoryEvent op) := by
  have pub : Public ⟨a.localCPU,a.n,a.size⟩ ⟨b.localCPU,b.n,b.size⟩ :=
    ⟨(request_eq a).trans (same.1.req.trans (request_eq b).symm),same.1.stack,same.1.base,by
      change (request a.localCPU a.n a.size).xs a.localCPU.mem =
        (request a.localCPU a.n a.size).xs b.localCPU.mem
      rw [request_eq,scalar_view,scalar_view]
      exact same.1.scalars⟩
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.resources (same.2.symm ▸ b.resources)
  obtain ⟨outA,left,value,rights⟩ := realize a ea (Walk.linked (base := a.cpu) x) f
  obtain ⟨outB,right,_⟩ := realize b eb (Walk.linked (base := b.cpu) y) g
  exact ⟨e,outA,outB,left,right,n,value,rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => sc c.cpu c.n c.size c.rom
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := ScheduledResult
  stepBound := fun c => instructionBound c.n
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_g1_lincomb

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨e,out,_,native,_,bound,result,rights⟩ :=
      complete_pair env env ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    refine ⟨out,e,native,bound,result,?_⟩
    intro observed hit access present
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp present
    exact rights observed hit a found
  · intro base a b ea eb same profile
    obtain ⟨e,x,y,left,right,_⟩ := complete_pair ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal

end kzg_g1_lincomb
end Crypto.Kzg.G1Lincomb.RISCV64
