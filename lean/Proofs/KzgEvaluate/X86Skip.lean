import Proofs.KzgEvaluate.X86ProbePath
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def rewindAt : Nat := 255
def scanDestination (i : Nat) := if i+1 < 4096 then scanAt else rewindAt
def skipEvents (s : Cpu) := parentTrace scanNext s
def skipRoot (s : Cpu) := execute scanNext s

theorem skip_public (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    skipEvents s = skipEvents t ∧ (skipEvents s).length ≤ 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide)
    [skipEvents,scanNext_bytes,scanNextOps,parentTrace,pc,sp,
    Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    step_mov_reg_mem,step_mov_mem_reg,step_add_operand,compareLimit,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem skip_grants (h : Running c s) : DataGrants c.auth scanNext s := by
  have ready := h.active.ready
  have inside (w : Bool) : ∀ p, DataByte ⟨w,counter s,8⟩ p → c.frame.area.Contains p := by
    rw [h.regs.counter_eq]
    rintro _ ⟨j,hj,rfl⟩
    have z := space ready.layout
    exact z.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)
  simp only [scanNext_bytes,scanNextOps,
    advance_bytes,advanceOps] <;>
    refine ⟨⟨[⟨false,counter s,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,
      ⟨[⟨true,counter s,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    first
    | simp only [List.mem_singleton,forall_eq,Bool.false_eq_true,if_false,if_true]
      first
      | exact fun p hp => ready.read p (.inr (inside false p hp))
      | exact fun p hp => ready.write p (.inl (inside true p hp))
    | simp (config := {decide := true}) (disch := first | exact h.live | rfl | decide)
        [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
        counter,step_mov_reg_mem,step_add_operand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem skip_path (h : AtIndex c s i (scanChoice false)) (live : (skipRoot s).ms = none) :
    c.Path s (skipEvents s) (skipRoot s) := by
  have r := h.running.active.ready
  have data := skip_grants h.running
  exact Walk.main (fragment_replay (fragments _).scanNextOK h.pc r.code r.rights data live)

variable {es : List (Event)}

structure Skipped (c : Context) (s t : Cpu) (i : Nat) (es : List (Event)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t (i+1) (scanDestination i)


theorem skip_native (h : AtIndex c s i (scanChoice false)) :
    let n := index s + 1#64
    let t := skipRoot s
    t.regs = s.regs.set .rcx n ∧ t.mem = s.mem.writeSize .q (counter s) n ∧
      t.rip = s.rip + (if n < 4096#64 then (-173#64)
        else 27#64) ∧ t.ms = none := by
  have z := h.running.active.ready.rights
  have live := h.running.live
  apply scanNext_effect s live
  rw [h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact (z.code 55 (by cases c.adx <;> decide +kernel)).1

theorem skip_checked (h : AtIndex c s i (scanChoice false)) (hi : i < 4096) :
    Skipped c s (skipRoot s) i (skipEvents s) := by
  have run := h.running
  have l := run.active.ready.layout
  have g := space l
  obtain ⟨regs,mem,pc,live⟩ := skip_native h
  have path := skip_path h live
  have eq : view (skipRoot s) = (view s).write64 (counter s) (index s + 1#64) := by
    rw [view,mem,Crypto.X86_64.byteView_write64]
  have only : Outside (cell c.entry) (view s) (view (skipRoot s)) := by
    rw [eq,run.regs.counter_eq]
    exact tick_outside l _ _
  have unchanged := Preserved.stack (r := c.req) only g.inside g.saved
  have active := run.active.step path unchanged
  have saved : Registers c.entry (skipRoot s) := by
    have r := run.regs
    constructor <;> rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly |
      exact r.roots | exact r.factors | exact r.inverse
  refine ⟨path,fun p hp => only p (mt (g.inside p) hp),
    ⟨⟨active,saved,live,run.mulCode,run.target,run.resume⟩,?_,?_⟩⟩
  · rw [pc,h.pc,h.indexEq,scanDestination,if_congr (tick_test hi) rfl rfl,BitVec.add_assoc]
    split <;> rfl
  · rw [tick_index run.regs saved _ eq,h.indexEq,BitVec.ofNat_add]

theorem skip_pair (h : AtIndex c s i (scanChoice false)) (g : AtIndex d t i (scanChoice false)) (same : Public c d)
    (hi : i < 4096) :
    ∃ u v es, Skipped c s u i es ∧ Skipped d t v i es ∧ es.length ≤ 5 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,n⟩ := skip_public pc sp h.running.live g.running.live
  exact ⟨_,_,_,skip_checked h hi,by rw [e];exact skip_checked g hi,n⟩

end Crypto.Kzg.Evaluate.X86_64
