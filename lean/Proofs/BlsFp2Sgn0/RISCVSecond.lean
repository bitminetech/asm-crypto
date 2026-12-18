import Proofs.BlsFp2Sgn0.RISCVStart
import Proofs.BlsFp2Sgn0.RISCVScanReplay

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
open Crypto.RISCV64 (Addr Access CPU reg_put)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64 (frameBase)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (reduceWords Reduction)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants DataGrants Replay fragment_replay observations)
open Crypto.Kzg.FrCanonical.RISCV64 (read_window)
open Crypto.Keccak256 (byteLength)

private abbrev runCore := Crypto.Poly1305.RISCV64.execute

variable {base : Addr} {c : Invocation base}

structure AfterFirst (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 40#64
  stack : s.reg 2#5 = frameBase c.cpu
  output : s.reg 9#5 = (outputRegion c.cpu).base
  input : s.reg 18#5 = (inputRegion c.cpu).base

theorem first_returns {s : CPU} {g : ChildPoint c false (calledFirst c)} (out : ComponentResult g s) : AfterFirst c s :=
  ⟨out.returns.trans g.link, out.stack.trans g.sp, (out.saved (2 : Fin 13)).trans (first_destination c),
    (out.saved (3 : Fin 13)).trans (first_source c)⟩

theorem at_image {s : CPU} {seen : List (List Access)} (path : LinkedRun base c.cpu seen s) (r : Image) :
    CodeGrants r.bytes (r.address base) s := by
  refine ⟨c.imageAlign r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  have held := path.keeps_exec _ _ (c.executable r)
  exact fun i fits => (allPerm_true_iff _ _ _ _).mp held i (by omega)

theorem scratch_read {s : CPU} {seen : List (List Access)} (path : LinkedRun base c.cpu seen s)
    (off : Nat) (align : off % 8 = 0) (fit : off + 8 ≤ 48) :
    (Access.read ((scratch c.cpu).base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have valid := regionSlice_valid _ _ _ c.stackValid (by decide : 240 + 48 ≤ 400)
  have aligned : (scratch c.cpu).base.toNat % 8 = 0 := by
    have position : (scratch c.cpu).base = frameBase c.cpu := scratch_location c.cpu
    rw [position, ← outer_location]
    exact outer_aligned c
  exact read_window s _ valid aligned (fun p held => path.keeps_read p 1
    (c.readStack p (regionSlice_inside _ _ _ c.stackValid (by decide : 240 + 48 ≤ 400) p held))) off align fit

private theorem begin_grants {s : CPU} {seen : List (List Access)} (before : LinkedRun base c.cpu seen s)
    (ready : AfterFirst c s) : DataGrants lowScan s := by
  have read := scratch_read before 0 (by decide) (by decide)
  have position : (scratch c.cpu).base = frameBase c.cpu := scratch_location c.cpu
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, position, ← ready.stack] at read
  refine ⟨?_, rfl, rfl, rfl, rfl, trivial⟩
  simp only [Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil, Bool.and_true]
  change (Access.read (s.reg 2#5 + 0#64) .double).permitted s.mem = true
  rw [BitVec.add_zero]
  exact read

def lowReady (s : CPU) := runCore lowScan s
def scanned (s : CPU) := runCore (loopCode 6) (lowReady s)

theorem low_effect (s : CPU) : FoldPreparation s (lowReady s) := by
  have h := fold_preparation s
  rw [← low_exact, lift_execute] at h
  exact h

theorem folded_effect (s : CPU) : Reduction (lowReady s) (scanned s) 6 := by
  unfold scanned
  rw [same_loop]
  exact Crypto.BlsFp2SignBit.RISCV64.StandardCall.fold_effect _ 6 (by decide) (low_effect s).count

theorem scanned_pc {s : CPU} (ready : AfterFirst c s) : (scanned s).pc = base + 68#64 := by
  rw [(folded_effect s).pc, if_neg (by decide), (low_effect s).pc, ready.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem carry_parity {s : CPU} {events : List (List Access)}
    (loop : Replay prefixBytes base (lowReady s) (loopCode 6) events (scanned s)) :
    (scanned s).reg 19#5 = parityBit (readLimbs s.mem (s.reg 2#5)) :=
  (loop.keeps_register 19#5 (by decide +kernel)).trans (low_effect s).parity

private theorem fold_zero (s : CPU) :
    (if (scanned s).reg 5#5 = 0#64 then 1#64 else 0#64) = zeroBit (readLimbs s.mem (s.reg 2#5)) := by
  have lowFacts := low_effect s
  rw [(folded_effect s).aggregate, lowFacts.cursor, lowFacts.accumulator, lowFacts.memory]
  simp [reduceWords, readLimbs, Crypto.BlsFpNeg.Words.orReduce, zeroBit, BitVec.add_assoc, BitVec.or_assoc]

def secondReady (s : CPU) := execute beforeSecond (scanned s)

def calledSecond (_ : Invocation base) (s : CPU) : CPU :=
  {(secondReady s).put 1#5 (base + 82#64) with pc := canonicalBase base}

private theorem prepared_pc {s : CPU} (ready : AfterFirst c s) : (secondReady s).pc = base + 78#64 := by
  rw [secondReady, (second_arguments (scanned s)).pc, scanned_pc ready, BitVec.add_assoc]
  rfl

private theorem execute_cons (op : ExtendedOp) (ops : List ExtendedOp) (s : CPU) :
    execute ops (op.step s) = execute (op :: ops) s := rfl

theorem second_effect {s : CPU} (ready : AfterFirst c s) :
    runCore secondTransfer (flagOp.step (scanned s)) = calledSecond c s := by
  calc
    runCore secondTransfer (flagOp.step (scanned s)) =
        execute (secondTransfer.map Crypto.AES128CTR.RISCV64.Op.core) (flagOp.step (scanned s)) :=
      (lift_execute secondTransfer (flagOp.step (scanned s))).symm
    _ = execute (flagOp :: secondTransfer.map Crypto.AES128CTR.RISCV64.Op.core) (scanned s) :=
      execute_cons flagOp _ _
    _ = execute (beforeSecond ++ [secondCall]) (scanned s) :=
      congrArg (fun ops => execute ops (scanned s)) (show flagOp :: _ = _ from second_exact)
    _ = calledSecond c s := by
      rw [execute_append]
      exact second_edge base (secondReady s) (prepared_pc ready)

private theorem linked_memory (s : CPU) (target link : Addr) :
    ({s.put 1#5 link with pc := target} : CPU).mem = s.mem := rfl

theorem second_memory (s : CPU) : (calledSecond c s).mem = s.mem := by
  rw [calledSecond, linked_memory]
  calc
    (secondReady s).mem = (scanned s).mem := (second_arguments (scanned s)).memory
    _ = (lowReady s).mem := (folded_effect s).memory
    _ = s.mem := (low_effect s).memory

private theorem second_register (s : CPU) (r : Crypto.RISCV64.Reg) (notZero : r ≠ 0#5) (notLink : r ≠ 1#5) :
    (calledSecond c s).reg r = (secondReady s).reg r := by
  change r ≠ (0 : Crypto.RISCV64.Reg) at notZero
  rw [calledSecond, linked_register, reg_put, if_neg notZero, if_neg notLink]

structure SecondFacts (c : Invocation base) (s : CPU) : Prop where
  registers : ChildRegisters c true (calledSecond c s)
  parity : (calledSecond c s).reg 19#5 = parityBit (readLimbs s.mem (scratch c.cpu).base)
  zero : (calledSecond c s).reg 20#5 = zeroBit (readLimbs s.mem (scratch c.cpu).base)
  output : (calledSecond c s).reg 9#5 = (outputRegion c.cpu).base

private theorem second_facts {s : CPU} (ready : AfterFirst c s) {events : List (List Access)}
    (loop : Replay prefixBytes base (lowReady s) (loopCode 6) events (scanned s)) : SecondFacts c s := by
  have lowFacts := low_effect s
  have fold := folded_effect s
  have args : SecondArguments (scanned s) (secondReady s) := second_arguments _
  have stack := fold.stack.trans (lowFacts.stack.trans ready.stack)
  have original : s.reg 2#5 = (scratch c.cpu).base := ready.stack.trans (scratch_location c.cpu).symm
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (second_register s 2#5 (by decide) (by decide)).trans (args.stack.trans stack)
  · rw [second_register s 10#5 (by decide) (by decide), args.input, fold.input, lowFacts.input, ready.input]
    rfl
  · exact (second_register s 11#5 (by decide) (by decide)).trans
      (args.localOutput.trans (stack.trans (scratch_location c.cpu).symm))
  · rw [calledSecond, linked_register, reg_put]
    rfl
  · rw [second_register s 19#5 (by decide) (by decide), args.low, carry_parity loop, original]
  · rw [second_register s 20#5 (by decide) (by decide), args.flag, fold_zero, original]
  · exact (second_register s 9#5 (by decide) (by decide)).trans
      (args.output.trans (fold.output.trans (lowFacts.output.trans ready.output)))

def betweenEvents (s : CPU) :=
  observations lowScan s ++ observations (loopCode 6) (lowReady s) ++ flagEvents (scanned s) ++
    observations secondTransfer (flagOp.step (scanned s))

theorem second_path {s : CPU} {seen : List (List Access)}
    (before : LinkedRun base c.cpu seen s) (ready : AfterFirst c s) :
    LinkedRun base s (betweenEvents s) (calledSecond c s) ∧ ChildPoint c true (calledSecond c s) ∧ SecondFacts c s := by
  obtain ⟨e₁, low⟩ := fragment_replay low_checked ready.pc (c.keeps_image before .beforeFlag)
    (at_image before .beforeFlag) (begin_grants before ready)
  have lowPath : LinkedRun base s (e₁ ++ []) (lowReady s) := .segment (image := .beforeFlag) trivial low (.done _)
  rw [List.append_nil] at lowPath
  have afterLow := before.append lowPath
  have effect := low_effect s
  have loopPC : (lowReady s).pc = base + 52#64 := by
    rw [effect.pc, ready.pc, BitVec.add_assoc]
    rfl
  have reads (i : Nat) (inside : i < 6) :
      (Access.read ((lowReady s).reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (lowReady s).mem = true := by
    have position : (scratch c.cpu).base = frameBase c.cpu := scratch_location c.cpu
    rw [effect.cursor, ready.stack, ← position]
    exact scratch_read afterLow _ (by omega) (by omega)
  obtain ⟨e₂, loop⟩ := loop_native base (lowReady s) 6 (by decide) loopPC effect.count
    (c.keeps_image afterLow .beforeFlag) (at_image afterLow .beforeFlag) reads
  have loopPath : LinkedRun base (lowReady s) (e₂ ++ []) (scanned s) :=
    .segment (image := .beforeFlag) trivial loop (.done _)
  rw [List.append_nil] at loopPath
  have flag : LinkedRun base (scanned s) (flagEvents (scanned s) ++ []) (flagOp.step (scanned s)) :=
    .flag (scanned_pc ready) (.done _)
  rw [List.append_nil] at flag
  have throughLoop := (lowPath.append loopPath).append flag
  have throughFlag := before.append throughLoop
  have flagPC : (flagOp.step (scanned s)).pc = (Image.afterFlag.address base) + BitVec.ofNat 64 0 := by
    change (scanned s).pc + 4#64 = base + 72#64 + BitVec.ofNat 64 0
    rw [scanned_pc ready, BitVec.add_zero, BitVec.add_assoc]
    rfl
  obtain ⟨e₃, transfer⟩ := fragment_replay second_checked flagPC (c.keeps_image throughFlag .afterFlag)
    (at_image throughFlag .afterFlag) (show DataGrants secondTransfer _ from ⟨rfl, rfl, rfl, trivial⟩)
  change Replay suffixBytes (Image.afterFlag.address base) (flagOp.step (scanned s)) secondTransfer e₃
    (runCore secondTransfer (flagOp.step (scanned s))) at transfer
  rw [second_effect ready] at transfer
  have last : LinkedRun base (flagOp.step (scanned s)) (e₃ ++ []) (calledSecond c s) :=
    .segment (image := .afterFlag) trivial transfer (.done _)
  rw [List.append_nil] at last
  have facts := second_facts ready loop
  have route := throughLoop.append last
  refine ⟨?_, component_ready c (before.append route) facts.registers, facts⟩
  rw [betweenEvents, ← low.observations_eq, ← loop.observations_eq, ← transfer.observations_eq]
  exact route

end Crypto.BlsFp2Sgn0.RISCV64
