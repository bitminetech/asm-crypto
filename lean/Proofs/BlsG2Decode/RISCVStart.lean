import Proofs.BlsG2Decode.RISCVDispatch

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
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes PairedInput Invocation ambient_pair)
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
open Crypto.BlsG2Double (readPoint)

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5
  bytes : callerBytes s = callerBytes t

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  res : Resources base cpu
  parser : ParserTables base cpu
  predicate : PredicateTables base cpu

variable {base : Addr}

structure Environment (c : Call base) extends Ambient (scopeAt base c.cpu) where
  initial : Machine
  board : ScalarBoard initial
  state : StateAgrees initial c.cpu

structure Trace (c : Call base) (ctx : Environment c) (events : List (List Access)) (m : Machine) (s : CPU) :
    Prop extends Path (scopeAt base c.cpu) ctx.schedule 0 ctx.initial c.cpu events m s where

variable {c d : Call base} {a : Environment c} {b : Environment d}

theorem Trace.extend (x : Trace c a e m s)
    (y : Path (scopeAt base c.cpu) a.schedule e.length m s f n t) : Trace c a (e ++ f) n t :=
  ⟨x.toPath.append (by simpa only [Nat.zero_add] using y)⟩

theorem Trace.board (x : Trace c a e m s) : ScalarBoard m := a.board.of_system x.system

theorem Trace.read (x : Trace c a e m s) (p : Addr) (hit : (fullStack c.cpu).Contains p) :
    s.mem.canRead p 1 = true := x.toPath.read_stack c.res.memory.readStack p hit

theorem Trace.write (x : Trace c a e m s) (p : Addr) (hit : (fullStack c.cpu).Contains p) :
    s.mem.canWrite p 1 = true := x.toPath.write_stack c.res.memory.writeStack p hit

theorem launch (c : Call base) (a : Environment c) :
    ∃ m t, Trace c a (observations parserLaunch c.cpu) m t ∧
      Pending base c.cpu t ∧ ParserReady base c.cpu t := by
  obtain ⟨last, out, run, state, sys, agree, own⟩ :=
    retire_parser_launch (env := a.schedule) (tick := 0) c.pc c.res a.board a.state
  have path := (show Trace c a (observations parserLaunch c.cpu) last out from ⟨⟨run, state, sys, own⟩⟩)
  exact ⟨last, out, path, parser_enter c.res c.pc path.toPath agree⟩

theorem parser_public (left : ParserReady base c.cpu s) (right : ParserReady base d.cpu t)
    (same : SamePublic c.cpu d.cpu) : PairedInput s t := by
  refine ⟨⟨left.pc.trans right.pc.symm, ?_⟩,
    (parser_encoding c.res left).trans (same.bytes.trans (parser_encoding d.res right).symm)⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
  · exact left.stack.trans ((congrArg (· - 416#64) same.stack).trans right.stack.symm)
  · rw [left.input, right.input, same.input]
  · rw [left.scratch, right.scratch]
    simp only [pointSlot, BlsFp12Conjugate.slice, fullStack, same.stack]

theorem through_parser (c d : Call base) (a : Environment c) (b : Environment d)
    (same : SamePublic c.cpu d.cpu) :
    ∃ e m n s t, e.length ≤ BlsG2Uncompress.RISCV64.instructionBound + 18 ∧
      Trace c a e m s ∧ Trace d b e n t ∧ ParserExit base c.cpu s ∧ ParserExit base d.cpu t := by
  obtain ⟨m, s, left, holdS, hs⟩ := launch c a
  obtain ⟨n, t, right, holdT, ht⟩ := launch d b
  rw [← parser_launch_public (c.pc.trans d.pc.symm) same.stack] at right
  obtain ⟨x, rfl⟩ := parser_invocation c.res c.parser hs
  obtain ⟨y, rfl⟩ := parser_invocation d.res d.parser ht
  let i := (observations parserLaunch c.cpu).length
  let envS := parserEnv x a.toAmbient (parser_included hs.toParserPosition (full_stack_valid c.res.memory))
    i left.board left.state
  let envT := parserEnv y b.toAmbient (parser_included ht.toParserPosition (full_stack_valid d.res.memory))
    i right.board right.state
  obtain ⟨e, u, v, bound, runS, runT, doneS, doneT, ownS, ownT⟩ :=
    ambient_pair x y envS envT (parser_public (c := c) (d := d) hs ht same)
  obtain ⟨lastS, pathS⟩ := parser_path runS ownS
  obtain ⟨lastT, pathT⟩ := parser_path runT ownT
  refine ⟨_, _, _, u, v, ?_, left.extend pathS.path, right.extend pathT.path,
    parser_exit c.res holdS hs pathS doneS, parser_exit d.res holdT ht pathT doneT⟩
  rw [List.length_append, observations_length]
  change 18 + e.length ≤ _
  omega

structure Parsed (base : Addr) (initial out : CPU) : Prop where
  pending : Pending base initial out
  pc : out.pc = base + (if (BlsG2Uncompress.reference (callerBytes initial)).isSome then 40#64 else 112#64)
  point : ∀ p, BlsG2Uncompress.reference (callerBytes initial) = some p →
    readPoint out.mem (pointSlot initial).base = p

theorem through_guard (c d : Call base) (a : Environment c) (b : Environment d)
    (same : SamePublic c.cpu d.cpu) :
    ∃ e m n s t, e.length ≤ BlsG2Uncompress.RISCV64.instructionBound + 19 ∧
      Trace c a e m s ∧ Trace d b e n t ∧ Parsed base c.cpu s ∧ Parsed base d.cpu t := by
  obtain ⟨e, m, n, s, t, bound, first, second, x, y⟩ := through_parser c d a b same
  obtain ⟨i, u, runS, pcS, holdS, posS⟩ := retire_parser_dispatch (env := a.schedule) (tick := e.length)
    x c.res first.board first.state
  obtain ⟨j, v, runT, pcT, holdT, posT⟩ := retire_parser_dispatch (env := b.schedule) (tick := e.length)
    y d.res second.board second.state
  rw [← routes_public (x.pc.trans y.pc.symm)] at runT
  refine ⟨_, i, j, u, v, ?_, first.extend runS, second.extend runT, ⟨holdS, ?_, posS⟩, ⟨holdT, ?_, posT⟩⟩
  · rw [List.length_append, observations_length, List.length_singleton]; omega
  · rw [pcS, x.status, BlsG2Uncompress.status]
    cases BlsG2Uncompress.reference (callerBytes c.cpu) <;> rfl
  · rw [pcT, y.status, BlsG2Uncompress.status]
    cases BlsG2Uncompress.reference (callerBytes d.cpu) <;> rfl

#print axioms Trace.extend
#print axioms Trace.board
#print axioms Trace.read
#print axioms Trace.write
#print axioms launch
#print axioms parser_public
#print axioms through_parser
#print axioms through_guard

end Crypto.BlsG2Decode.RISCV64
