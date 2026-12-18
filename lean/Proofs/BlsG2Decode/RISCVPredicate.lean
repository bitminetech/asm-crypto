import Proofs.BlsG2Decode.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG2InSubgroup (bit test)
open Crypto.BlsG2InSubgroup.RISCV64 (Complete native_pair stepsBound Same flagRegion)
open Crypto.BlsG2Double (readPoint decode)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsClearCofactor.RISCV64 (Included)

variable {base : Addr} {point : BlsG2Neg.Point}
  {c d : Call base} {a : Environment c} {b : Environment d}

theorem enter_predicate (run : Trace c a e m s) (parsed : Parsed base c.cpu s)
    (success : BlsG2Uncompress.reference (callerBytes c.cpu) = some point) :
    ∃ n t, Trace c a (e ++ observations subgroupLaunch s) n t ∧ Pending base c.cpu t ∧
      AtPredicate base c.cpu t point := by
  have atCall : s.pc = base + 40#64 := by simpa [success] using parsed.pc
  obtain ⟨n, t, step, entry, hold, read⟩ :=
    retire_subgroup_dispatch (env := a.schedule) (tick := e.length) atCall parsed.pending
      c.res run.board run.state
  have path := run.extend step
  refine ⟨n, t, path, hold, ⟨⟨hold.stack, ?_, ?_⟩, entry.pc, entry.link, success, ?_,
    hold.shared c.res, path.read, path.write⟩⟩
  · exact entry.point.trans ((Core.riscv.point_base (c.cpu.reg 2)).trans hold.stack.symm)
  · exact entry.flag.trans ((Core.riscv.flag_base (c.cpu.reg 2)).trans
      (congrArg (· + 288#64) hold.stack.symm))
  · change readPoint t.mem (t.reg 10#5) = point
    rw [entry.point, read]; exact parsed.point _ success

structure GroupResult (base : Addr) (initial s : CPU) (p : BlsG2Neg.Point) : Prop where
  pending : Pending base initial s
  pc : s.pc = base + 48#64
  flag : s.mem.read64 (s.reg 2#5 + 288#64) = bit (test (decode p))
  point : readPoint s.mem (pointSlot initial).base = p

theorem group_result {start : CPU} {ctx : MemorySchedule (scopeAt base c.cpu).protected}
    (entry : AtPredicate base c.cpu start point) (hold : Pending base c.cpu start)
    {env : (admit_subgroup c.res c.predicate entry).Environment}
    (result : Complete env s e)
    (path : Borrowed (scopeAt base c.cpu) (BlsG2InSubgroup.RISCV64.scopeAt start) ctx tick m start e n t)
    (agree : BorrowAgreement (scopeAt base c.cpu).protected s t) :
    GroupResult base c.cpu t point := by
  have valid := full_stack_valid c.res.memory
  have split := subgroup_disjoint entry.toPlaced valid
  have sp : t.reg 2 = start.reg 2 := (native_agree_reg agree _).trans result.caller.sp
  have dst : t.reg 18 = start.reg 18 := (native_agree_reg agree _).trans (result.caller.saved (3 : Fin 13))
  have keep : Pending base c.cpu t := by
    refine hold.advance c.res.memory sp dst ((native_agree_reg agree _).trans result.platform.1)
      ((native_agree_reg agree _).trans result.platform.2) ?_
    intro p held region
    apply path.frame p held
    intro owned
    rcases region with away | saved
    · exact away (predicate_region entry.toPlaced valid p owned)
    have tail : (Core.riscv.slot (c.cpu.reg 2) .saved).Contains p :=
      Crypto.HMACSHA256.regionSlice_subset _ 3792 104 3792 112 valid (by decide) (by decide)
        (by change _ ≤ 3904; decide) p saved
    rcases owned with work | flag
    · change (predicateStack start).Contains p at work
      rw [subgroup_stack entry.toPlaced] at work
      exact Core.riscv.separate _ valid .predicate .saved (by decide) p ⟨work, tail⟩
    · rw [subgroup_flag entry.toPlaced] at flag
      exact Core.riscv.separate _ valid .flag .saved (by decide) p ⟨flag, tail⟩
  refine ⟨keep, agree.pc.symm.trans (result.caller.pc.trans entry.link), ?_, ?_⟩
  · change t.mem.read64 (t.reg 2 + 288#64) = _
    rw [sp, ← entry.flag]
    have value : s.mem.read64 (start.reg 11) =
        bit (test (decode (readPoint start.mem (start.reg 10)))) := result.value
    rw [entry.written] at value
    refine Eq.trans ?_ value
    apply read64_eq_of_cells
    intro i
    have validFlag : (flagRegion start).Valid := by
      rw [subgroup_flag entry.toPlaced]; exact Core.riscv.slot_valid _ valid .flag
    have inside := caller_region_contains_offset _ validFlag _ i.isLt
    rw [subgroup_flag entry.toPlaced] at inside
    have addr : start.reg 11 = (flagSlot c.cpu).base := congrArg (·.base) (subgroup_flag entry.toPlaced)
    rw [addr]
    exact (agree.memory _ (.inr (.inl (Core.riscv.inside _ valid .flag _ inside)))).symm
  · have src : start.reg 10 = (pointSlot c.cpu).base := congrArg (·.base) (subgroup_point entry.toPlaced)
    rw [← src, ← entry.written]
    have source : (BlsG2Double.pointRegion (start.reg 10)).Valid := by
      rw [src]; exact point_slot_valid c.res.memory
    apply point_frame source
    intro p hit
    have held : (pointSlot c.cpu).Contains p := by rw [src] at hit; exact hit
    exact path.frame p (.inr (.inl (point_slot_inside c.res.memory held))) (fun own =>
      own.elim (fun w => split.2.1 p ⟨w, hit⟩) (fun f => split.2.2 p ⟨hit, f⟩))

theorem run_predicate (x : Trace c a e m s) (y : Trace d b e n t)
    (hs : Pending base c.cpu s) (ht : Pending base d.cpu t)
    (left : AtPredicate base c.cpu s point) (right : AtPredicate base d.cpu t point)
    (same : SamePublic c.cpu d.cpu) :
    ∃ f i j u v, f.length ≤ stepsBound ∧ Trace c a (e ++ f) i u ∧ Trace d b (e ++ f) j v ∧
      GroupResult base c.cpu u point ∧ GroupResult base d.cpu v point := by
  have sp : s.reg 2 = t.reg 2 := by rw [left.stack, right.stack]; exact congrArg (· - 416#64) same.stack
  have publicRegs : Same s t :=
    ⟨left.pc.trans right.pc.symm, sp, left.point.trans (sp.trans right.point.symm),
      left.flag.trans ((congrArg (· + 288#64) sp).trans right.flag.symm), left.link.trans right.link.symm⟩
  let u := admit_subgroup c.res c.predicate left
  let v := admit_subgroup d.res d.predicate right
  let first := predicateEnv u a.toAmbient
    (predicate_included left.toPlaced left.pc (full_stack_valid c.res.memory)) e.length x.board x.state
  let second := predicateEnv v b.toAmbient
    (predicate_included right.toPlaced right.pc (full_stack_valid d.res.memory)) e.length y.board y.state
  obtain ⟨l, r, f, len, lrun, rrun⟩ := native_pair first second publicRegs
  obtain ⟨i, outA, pathA, agreeA⟩ := predicate_path lrun
  obtain ⟨j, outB, pathB, agreeB⟩ := predicate_path rrun
  exact ⟨f, i, j, outA, outB, len, x.extend pathA.path, y.extend pathB.path,
    group_result (c := c) left hs lrun pathA agreeA,
    group_result (c := d) right ht rrun pathB agreeB⟩

#print axioms enter_predicate
#print axioms group_result
#print axioms run_predicate

end Crypto.BlsG2Decode.RISCV64
