import Proofs.KzgFft.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.Fft.ARM64.Nested
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG1Compress.ARM64 (platform_of_view)

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (words residue words_same)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
private theorem view_owned_cells (scope : BorrowScope) (s : State) (p : Address)
    (owned : scope.exclusive p) : (restrictedCPU scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem request_eq {base : Address} (c : Call base) :
    request c.localCPU c.k c.inverse = request c.cpu c.k c.inverse := by
  simp only [request,Call.localCPU,restrictedCPU,view_reg]

private theorem inputs_eq {base : Address} (c : Call base) (r : Request) :
    r.answer c.localCPU.mem = r.answer c.cpu.mem := by
  suffices h : ∀ a i n, words a c.localCPU.mem i n = words a c.cpu.mem i n by
    simp only [Request.answer,h]
  intro a i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue, readLimbs, Call.localCPU, restrictedCPU, view_mem, restricted_read64]

variable {base : Address} {parent : BorrowScope}

def CanRead (c : Call base) (outer : BorrowScope) := ∀ p, (scopeAt base c.cpu c.k c.inverse).protected p → outer.protected p
def CanUse (c : Call base) (outer : BorrowScope) := ∀ p, (scopeAt base c.cpu c.k c.inverse).exclusive p → outer.exclusive p

structure Run (c : Call base) (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) (events : List InstructionObservation) (out : State) : Prop where
  path : LinkedSchedule (imageAt base) env tick c.cpu events out
  framed : FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨c.cpu,fpcr⟩ events ⟨out,fpcr⟩
  result : ScheduledResult c out
  access : ∀ e ∈ events, CallAccess parent (observedAccessEvent e)
  kept : ∀ p, parent.protected p → ¬(scopeAt base c.cpu c.k c.inverse).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem run (c : Call base) (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) (fpcr : BitVec 32)
    (protect : CanRead c parent) (use : CanUse c parent)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : Result ⟨c.localCPU,c.k,c.inverse⟩ u) :
    ∃ out, Run c env tick fpcr events out := by
  have plat := path_platform path
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu c.k c.inverse) c.cpu.mem)
  have safe : ∀ e ∈ events, CallAccess parent (observedAccessEvent e) := by
    intro e he
    have g := grants e he
    exact ⟨fun p h => protect p (g.1 p h),fun p h => use p (g.2.1 p h),g.2.2⟩
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath safe env tick c.cpu rfl (fun _ _ => rfl)
  rw [localOut] at plat
  have platform := platform_of_view (scopeAt base c.cpu c.k c.inverse) plat
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  refine ⟨out, scheduled, lift_schedule scheduled fpcr, ⟨(reg .x0).trans r.status, ?_, ?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, safe, fun p h off => (mem p h).symm.trans (outside p off)⟩
  · have v : (request c.localCPU c.k c.inverse).Valid := c.invocation.ready.layout.valid
    rw [request_eq] at v
    have original := r.output
    change words (request c.localCPU c.k c.inverse).state (restrictedCPU (scopeAt base c.cpu c.k c.inverse) full).mem 0 (request c.localCPU c.k c.inverse).n =
      (request c.localCPU c.k c.inverse).answer c.localCPU.mem at original
    rw [request_eq,inputs_eq] at original
    refine Eq.trans (words_same v.state 0 _ (by simp [Request.state]) ?_) original
    intro j _ hj p hit
    have h : (scopeAt base c.cpu c.k c.inverse).exclusive p := .inr (v.dataSlot (by simpa using hj) p hit)
    exact (mem p (protect p (.inr h))).symm.trans (view_owned_cells _ full p h).symm
  · intro p held offStack offOutput
    exact (mem p (protect p held)).symm.trans (outside p (fun h => h.elim offStack offOutput))

theorem paired_local {base : Address} (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound a.k ∧
      Result ⟨a.localCPU,a.k,a.inverse⟩ u ∧ Result ⟨b.localCPU,b.k,b.inverse⟩ v := by
  have pub : Public ⟨a.localCPU,a.k,a.inverse⟩ ⟨b.localCPU,b.k,b.inverse⟩ :=
    ⟨same.1.base,same.1.stack,(request_eq a).trans (same.1.req.trans (request_eq b).symm)⟩
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.invocation b.invocation same.2
  have pa : a.localCPU.pc = base := a.pc
  have pb : b.localCPU.pc = base := b.pc
  change LinkedExecution (imageAt a.localCPU.pc) a.localCPU e u at x
  change LinkedExecution (imageAt b.localCPU.pc) b.localCPU e v at y
  rw [pa] at x
  rw [pb] at y
  exact ⟨u,v,e,x,y,n,f,g⟩

end Crypto.Kzg.Fft.ARM64.Nested
