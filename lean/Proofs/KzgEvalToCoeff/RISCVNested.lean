import Proofs.KzgFft.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.Fft.RISCV64.Nested
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.Kzg.Fft.RISCV64.Linked (Loaded Replay restore_replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

open Crypto.Kzg.BatchInverse (words residue words_same)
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

variable {base : Addr} {parent : BorrowScope}

def CanRead (c : Call base) (outer : BorrowScope) := ∀ p, (sc c.cpu c.k c.inverse).protected p → outer.protected p
def CanUse (c : Call base) (outer : BorrowScope) := ∀ p, (sc c.cpu c.k c.inverse).exclusive p → outer.exclusive p

structure Run (c : Call base) (env : MemorySchedule parent.protected) (tick : Nat) (events : Events) (out : CPU) : Prop where
  path : ∃ final, SailRun c.cpu.pc env tick c.machine c.cpu events final out ∧
    Crypto.BlsClearCofactor.RISCV64.Retirement env tick c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final
  result : ScheduledResult c out
  access : ∀ e ∈ events, ∀ a ∈ e, CallAccess parent (memoryEvent a)
  kept : ∀ p, parent.protected p → ¬(sc c.cpu c.k c.inverse).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem run (c : Call base) (env : MemorySchedule parent.protected) (tick : Nat) (ram : ∀ p, parent.protected p → RAMWindow p 1)
    (protect : CanRead c parent) (use : CanUse c parent)
{u : CPU} {e : Events}
    (run : Replay (images c.cpu.pc) c.localCPU e u) (result : Result ⟨c.localCPU,c.k,c.inverse⟩ u) :
    ∃ out, Run c env tick e out := by
  have rights := run.borrowed_accesses (restricted_scope (sc c.cpu c.k c.inverse) c.cpu.mem)
  have safe : ∀ i ∈ e, ∀ op ∈ i, CallAccess parent (memoryEvent op) := by
    intro i hi op ho
    have g := rights i hi op ho
    exact ⟨fun p h => protect p (g.1 p h),fun p h => use p (g.2.1 p h),g.2.2⟩
  obtain ⟨serial,p,eq,frame⟩ := restore_replay run c.cpu rfl
  have held : ∀ x, codeBytes c.cpu x → parent.protected x := fun p h => protect p (.inl (.inl h))
  obtain ⟨out,path,same⟩ := p.scheduled env tick (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (safe i hi a ha)) (fun i j hj => held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨fin,sail,v,sys⟩ := scheduled_transfer_preserves_system c.cpu path c.code
    c.place held ram safe c.board c.state
  have reg (i) : out.reg i = serial.reg i := by rw [CPU.reg,← same.registers];rfl
  have platform (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = c.cpu.reg i :=
    (reg i).trans (replay_platform c.cpu c.cpu serial p c.code i hi)
  rw [eq] at result
  refine ⟨out,⟨fin,sail,sail.retirement,v,sys⟩,⟨⟨?_,(reg _).trans result.status,same.pc.symm.trans result.pc,
    (reg _).trans result.stack,fun i => (reg _).trans (result.saved i)⟩,
    platform _ (.inl rfl),platform _ (.inr rfl),fun x h off =>
      (same.memory x (protect x h)).symm.trans (frame x off)⟩,safe,fun x h off => (same.memory x h).symm.trans (frame x off)⟩
  have valid : (request c.localCPU c.k c.inverse).Valid := c.resources.ready.layout.valid
  rw [request_eq] at valid
  have original := result.output
  change words (request c.localCPU c.k c.inverse).state (restrictedCPU (sc c.cpu c.k c.inverse) serial).mem 0 (request c.localCPU c.k c.inverse).n =
      (request c.localCPU c.k c.inverse).answer c.localCPU.mem at original
  rw [request_eq,inputs_eq] at original
  refine Eq.trans (words_same valid.state 0 _ (by simp [Request.state]) ?_) original
  intro j _ hj x hit
  have h : (sc c.cpu c.k c.inverse).exclusive x := .inr (valid.dataSlot (by simpa using hj) x hit)
  exact (same.memory x (protect x (.inr h))).symm.trans (view_owned_cells _ serial x h).symm


theorem paired_local (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, Replay (images a.cpu.pc) a.localCPU e u ∧ Replay (images b.cpu.pc) b.localCPU e v ∧
      e.length ≤ instructionBound a.k ∧ Result ⟨a.localCPU,a.k,a.inverse⟩ u ∧
      Result ⟨b.localCPU,b.k,b.inverse⟩ v := by
  have pub : Public ⟨a.localCPU,a.k,a.inverse⟩ ⟨b.localCPU,b.k,b.inverse⟩ :=
    ⟨same.base,same.stack,(request_eq a).trans (same.req.trans (request_eq b).symm)⟩
  exact local_pair pub a.resources b.resources

end Crypto.Kzg.Fft.RISCV64.Nested
