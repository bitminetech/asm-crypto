import Proofs.KzgEvaluate.RISCVExecution

namespace Crypto.Kzg.Evaluate.RISCV64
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


open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table fixedRegion constants)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
variable {base : Addr} {c : Caller base} {env : c.Environment} {m : Machine} {mem : Arm64.Memory}



variable {e : Entry c env m mem} {es : Events} {t s : CPU}


open Crypto.Kzg.BatchInverse (words residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem inputs_eq (c : Caller base) (r : Request) :
    r.inputs c.ctx.entry.mem = r.inputs c.cpu.mem := by
  suffices ∀ i n, words r.input c.ctx.entry.mem i n = words r.input c.cpu.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [Request.atZ,residue,readLimbs,Caller.ctx,restrictedCPU,view_mem,restricted_read64]

private theorem answer_eq (c : Caller base) (r : Request) :
    r.answer c.ctx.entry.mem = r.answer c.cpu.mem := by
  rw [Request.answer,Request.answer,Request.polynomial,Request.polynomial,inputs_eq]
  simp only [Request.atZ,residue,readLimbs,Caller.ctx,restrictedCPU,view_mem,restricted_read64]

theorem Visit.frame (v : Visit e es t) (o : Origin c s) (p : Addr)
    (hp : ¬(sc c.cpu).exclusive p) : (overlay c s t).mem.cells p = c.cpu.mem.cells p :=
  (overlay_out (c := c) (s := s) (t := t) (p := p) (mt (c.own p) hp)).trans (o.frame p hp)

private theorem output_same (r : Request) (valid : r.Valid) (x y : Arm64.Memory)
    (same : ∀ p, r.dest.Contains p → x.cells p = y.cells p) :
    residue x r.result = residue y r.result := by
  rw [show r.result = r.dest.base from rfl]
  exact BatchInverse.scalar_same (a := r.dest) (m := x) (n := y) valid.result rfl same

theorem Visit.complete {u : CPU} {fs : Events} (v : Visit e es t) (o : Origin c s)
    (tail : Suffix c.ctx (shadow c s t) u fs) :
    ∃ out, Execution c env ((preludeTrace c.ctx ++ es) ++ fs) out ∧ ScheduledResult c out ∧
      Allowed c ((preludeTrace c.ctx ++ es) ++ fs) := by
  have rights := tail.path.borrowed_accesses (restricted_scope (sc c.cpu) (overlay c s t).mem)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay (scope := sc c.cpu) tail.path (overlay c s t) rfl
  obtain ⟨out,path,same⟩ := p.scheduled env.schedule ((preludeTrace c.ctx).length + es.length) (v.agree o)
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j hj => c.held _ ⟨i,j,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨n,child,state,sys⟩ := DomainSerial.finish v.run
  obtain ⟨fin,sail,done,stable⟩ := scheduled_transfer_preserves_system c.cpu path v.code
    v.place c.held c.ram rights ((c.board.of_system e.system).of_system sys) state
  have reg (i) : out.reg i = serial.reg i := by rw [CPU.reg,← same.registers];rfl
  have platform (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = c.cpu.reg i :=
    (reg i).trans ((replay_platform c.cpu (overlay c s t) serial p (v.initial_code o) i hi).trans (v.reg i hi))
  have result := tail.result
  rw [eq] at result
  refine ⟨out,⟨m,mem,e,n,fin,t,es,fs,rfl,child,sail,done,e.system.trans (sys.trans stable)⟩,
    ⟨⟨?_,(reg _).trans result.status,same.pc.symm.trans result.pc,
      (reg _).trans result.stack,fun i => (reg _).trans (result.saved i)⟩,
      platform _ (.inl rfl),platform _ (.inr rfl),fun p hp off =>
      (same.memory p hp).symm.trans ((frame p off).trans (v.frame o p off))⟩,?_⟩
  · have answer : residue (restrictedCPU (sc c.cpu) serial).mem (request c.cpu).result =
        FrInverse.encodeValue ((request c.cpu).answer c.cpu.mem) := result.output.trans (congrArg FrInverse.encodeValue (answer_eq c c.ctx.req))
    refine Eq.trans (output_same (request c.cpu) c.resources.ready.layout.valid out.mem
      (restrictedCPU (sc c.cpu) serial).mem ?_) answer
    intro p hp
    have owned : (sc c.cpu).exclusive p := .inr (.inr hp)
    exact (same.memory p (.inr owned)).symm.trans (owned_cells _ serial p owned).symm
  · intro i hi
    rcases List.mem_append.mp hi with before|last
    · exact (List.mem_append.mp before).elim (e.allowed i) (v.allowed i)
    exact rights i last


open Crypto.Kzg.BatchInverse (residue)

theorem reference_output {base} (c : Caller base) {out} (h : ScheduledResult c out) :
    reference (residue c.cpu.mem (request c.cpu).z) ((request c.cpu).inputs c.cpu.mem) =
      .ok (residue out.mem (request c.cpu).result) := by
  have valid : (request c.cpu).Canonical c.ctx.entry.mem := c.resources.inputs.valid
  have eq := valid.answer_eq
  rw [Request.answer,Request.polynomial,inputs_eq] at eq
  rw [h.output]
  simpa only [Request.answer,Request.polynomial,Request.atZ,residue,readLimbs,Caller.ctx,restrictedCPU,
    view_mem,restricted_read64] using eq

#print axioms reference_output
end Crypto.Kzg.Evaluate.RISCV64
