import Proofs.KzgBlobToPoly.RISCVFinish
import Proofs.KzgFrFromBytes.RISCVTrace

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg pc_advance)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations observations_append execute)
open Crypto.Kzg.FrFromDigest (digestAt)

structure SamePublic {base : Addr} (c d : Invocation base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  output : c.cpu.reg 12#5 = d.cpu.reg 12#5
  input : c.cpu.reg 10#5 = d.cpu.reg 10#5
  countPointer : c.cpu.reg 11#5 = d.cpu.reg 11#5
  count : c.n = d.n
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5
  encodings : inputs c = inputs d

theorem SamePublic.outputs {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    outputs c = outputs d := congrArg writtenPrefix same.encodings

private theorem Parser.Trace.matched {base : Addr} {a b : Parser.ChildInvocation base}
    (same : Crypto.Kzg.FrFromBytes.RISCV64.SamePublic a b)
    {left right : List (List Access)} (one : Parser.Trace a left) (two : Parser.Trace b right) :
    left = right := by
  cases one with
  | accept ok trace =>
    cases two with
    | accept okB other => exact Crypto.Kzg.FrFromBytes.RISCV64.public_accept same ok okB trace other
    | reject noB _ => exact (noB ((Crypto.Kzg.FrFromBytes.RISCV64.public_valid same).mp ok)).elim
  | reject no trace =>
    cases two with
    | accept okB _ => exact (no ((Crypto.Kzg.FrFromBytes.RISCV64.public_valid same).mpr okB)).elim
    | reject noB other => exact Crypto.Kzg.FrFromBytes.RISCV64.public_reject same no noB trace other

private theorem test_trace {s t : CPU} (pc : s.pc = t.pc) : observations testIndex s = observations testIndex t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

private theorem preparation_matched {base : Addr} {c d : Invocation base} {s t : CPU} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (inside : i < c.n) :
    prepareTrace s = prepareTrace t := by
  have nextC := test_pc left.pc left.index left.count (Nat.le_of_lt inside) c.count_fits
  have insideB : i < d.n := same.count ▸ inside
  have nextD := test_pc right.pc right.index right.count (Nat.le_of_lt insideB) d.count_fits
  rw [if_neg (ne_of_lt inside)] at nextC
  rw [if_neg (ne_of_lt insideB)] at nextD
  let body := operands ++ [call]
  obtain ⟨shape, cert⟩ := Option.isSome_iff_exists.mp
    (show (publicPath body [0#5, 19#5, 18#5, 20#5]).isSome = true by decide +kernel)
  have flow : PublicFlow [0#5, 19#5, 18#5, 20#5] (tested s) (tested t) := by
    refine ⟨nextC.trans nextD.symm, ?_⟩
    intro r held
    rw [test_effect, test_effect, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_advance]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact left.output.trans (same.output.trans right.output.symm)
    · exact left.input.trans (same.input.trans right.input.symm)
    · exact left.index.trans right.index.symm
  unfold prepareTrace
  rw [test_trace (left.pc.trans right.pc.symm), (public_path cert flow).1]

set_option maxHeartbeats 2000000 in
theorem Iteration.matched {base : Addr} {c d : Invocation base} {s t a b : CPU} {i : Nat}
    {leftEvents rightEvents : List (List Access)} (same : SamePublic c d)
    (left : Cursor c s i) (right : Cursor d t i) (inside : i < c.n)
    (progressA : Progress c s i) (progressB : Progress d t i)
    (one : Iteration c s a i leftEvents) (two : Iteration d t b i rightEvents) :
    leftEvents = rightEvents := by
  have far : i < d.n := same.count ▸ inside
  have x := prepare left inside progressA.resources
  have y := prepare right far progressB.resources
  obtain ⟨h, childLeft, traceA, eqLeft⟩ := one.observation
  obtain ⟨k, childRight, traceB, eqRight⟩ := two.observation
  have inputsSame : digestAt s.mem (inputAt c i).base = digestAt t.mem (inputAt d i).base := by
    rw [input_preserved inside progressA.keptInput, input_preserved far progressB.keptInput]
    exact Option.some.inj ((inputs_lookup c inside).symm.trans
      ((congrArg (fun xs => xs[i]?) same.encodings).trans (inputs_lookup d far)))
  have paired : Crypto.Kzg.FrFromBytes.RISCV64.SamePublic (Parser.projected h) (Parser.projected k) := by
    refine ⟨x.point.stack.trans ((congrArg (· - 112#64) same.stack).trans y.point.stack.symm), ?_, ?_,
      x.point.link.trans y.point.link.symm, ?_⟩
    · change (preCall s).reg 10#5 = (preCall t).reg 10#5
      rw [x.point.input, y.point.input]
      exact congrArg (· + BitVec.ofNat 64 (32 * i)) same.input
    · change (preCall s).reg 11#5 = (preCall t).reg 11#5
      rw [x.point.output, y.point.output]
      exact congrArg (· + BitVec.ofNat 64 (32 * i)) same.output
    · change digestAt (Crypto.BlsFp6Mul.RISCV64.restrictMem _ (preCall s).mem) ((preCall s).reg 10#5) =
        digestAt (Crypto.BlsFp6Mul.RISCV64.restrictMem _ (preCall t).mem) ((preCall t).reg 10#5)
      rw [Parser.digest_view, Parser.digest_view, x.memory, y.memory, x.point.input, y.point.input]
      exact inputsSame
  rw [eqLeft, eqRight, preparation_matched same left right inside, Parser.Trace.matched paired traceA traceB]

theorem success_matched {base : Addr} {c d : Invocation base} {s t : CPU} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (done : i = c.n) :
    successfulTailTrace s = successfulTailTrace t := by
  have iD : i = d.n := done.trans same.count
  have one : (tested s).pc = base + 60#64 := by rw [test_pc left.pc left.index left.count (by omega) c.count_fits, if_pos done]
  have two : (tested t).pc = base + 60#64 := by rw [test_pc right.pc right.index right.count (by omega) d.count_fits, if_pos iD]
  have obs (p : CPU) : observations [success] p = [[.fetch p.pc 2]] := rfl
  rw [successfulTailTrace, successfulTailTrace, test_trace (left.pc.trans right.pc.symm), obs, obs, one, two]

theorem failure_matched {s t : CPU} (pc : s.pc = t.pc) :
    failingTailTrace s = failingTailTrace t := by
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

theorem resume_matched {s t : CPU} (pc : s.pc = t.pc) (left : s.reg 10#5 = 0) (right : t.reg 10#5 = 0) :
    resumeTrace s = resumeTrace t := by
  have same : (checkedStatus s).pc = (checkedStatus t).pc := by
    rw [checkedStatus, checkedStatus, status_effect, status_effect, left, right, pc_advance, pc_advance, pc]
  have trace (q : CPU) : observations increment q = [[.fetch q.pc 2], [.fetch (q.pc + 2#64) 2]] := rfl
  rw [resumeTrace, resumeTrace, failure_matched pc, trace, trace, same]

theorem entry_matched {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    observations enter c.cpu = observations enter d.cpu := by
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp
    (show (publicPath enter [0#5, 2#5, 10#5, 11#5, 12#5]).isSome = true by decide +kernel)
  have flow : PublicFlow [0#5, 2#5, 10#5, 11#5, 12#5] c.cpu d.cpu := by
    refine ⟨c.pc.trans d.pc.symm, ?_⟩
    intro r held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact same.stack
    · exact same.input
    · exact same.countPointer
    · exact same.output
  exact (public_path cert flow).1

theorem leave_matched {base : Addr} {c d : Invocation base} {s t : CPU} (same : SamePublic c d)
    (one : ExitPoint c s) (two : ExitPoint d t) :
    observations leave s = observations leave t := by
  let body := loadSlots ++ [Crypto.X25519.Add.RISCV64.scalar (.addi 2 2 112) 2]
  let ret := Crypto.X25519.Add.RISCV64.scalar .ret 2
  have shape : leave = body ++ [ret] := by simp [body, ret, leave, List.append_assoc]
  obtain ⟨out, cert⟩ := Option.isSome_iff_exists.mp
    (show (publicPath body [2#5]).isSome = true by decide +kernel)
  have stack := one.stack.trans ((congrArg (· - 112#64) same.stack).trans two.stack.symm)
  have flow : PublicFlow [2#5] s t := ⟨one.pc.trans two.pc.symm, fun r hit => List.mem_singleton.mp hit ▸ stack⟩
  have check := public_path cert flow
  rw [shape, observations_append body [ret] s, observations_append body [ret] t, check.1]
  have last (u : CPU) : observations [ret] u = [[.fetch u.pc 2]] := rfl
  rw [last, last, check.2.pc]

end Crypto.Kzg.BlobToPoly.RISCV64
