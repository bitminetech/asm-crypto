import Proofs.BlsFp2Sgn0.RISCVTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Access Addr CPU Reg BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpCanonical.RISCV64 (savedReg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem view_register restrictMem restricted_scope restricted_read8 restricted_read64 restricted_exec restricted_read restricted_write step_view accesses_view op_frame)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.Poly1305.RISCV64 (Replay fetch Op)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

private theorem readLimbs_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [view_mem, readLimbs, restricted_read64]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
private noncomputable def clipped {base : Addr} (c : AmbientInvocation base) : Invocation base where
  cpu := view (scope base c.cpu) c.cpu
  pc := c.pc
  images := by
    intro r i hi
    change UInt8.ofBitVec ((restrictMem (scope base c.cpu) c.cpu.mem).read8
      (r.address base + BitVec.ofNat 64 i)) = _
    rw [restricted_read8]
    exact c.images r i hi
  executable := by
    intro r
    change (restrictMem (scope base c.cpu) c.cpu.mem).canExec (r.address base) (byteLength r.bytes + 2) = true
    rw [restricted_exec (scope := scope base c.cpu) (m := c.cpu.mem) (by
      intro i valid
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) _ valid⟩))]
    exact c.executable r
  imageValid := c.imageValid
  imageAlign := c.imageAlign
  stackAlign := c.stackAlign
  returnAlign := c.returnAlign
  outputAlign := c.outputAlign
  inputAlign := c.inputAlign
  constantsAlign := c.constantsAlign
  stackRoom := c.stackRoom
  stackValid := c.stackValid
  inputValid := c.inputValid
  outputValid := c.outputValid
  constantsValid := c.constantsValid
  stackOutput := c.stackOutput
  scopeSeparated := c.scopeSeparated
  readInput := fun p h => restrict_byte_read (.inl (.inr (.inr h))) (c.readInput p h)
  readConstants := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.readConstants p h)
  readStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readStack p h)
  writeStack := fun p h => restrict_byte_write (.inr h) (c.writeStack p h)
  writeOutput := fun p h => restrict_byte_write (.inl h) (c.writeOutput p h)
  lowCanonical := (readLimbs_view _ _ _).symm ▸ c.lowCanonical
  highCanonical := (readLimbs_view _ _ _).symm ▸ c.highCanonical
  constants := (readLimbs_view (scope base c.cpu) c.cpu (constantPool base).base).trans c.constants
  inverse := (restricted_read64 _ _ _).trans c.inverse
  permissions := restricted_scope _ _

private theorem poly_fetch_view (sc : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) :
    fetch bytes base (view sc s) = fetch bytes base s := by
  unfold fetch
  simp only [Crypto.BlsFp6Mul.RISCV64.view_pc, view_mem]
  congr 1
  funext i
  congr 1
  unfold fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro o _
  change UInt8.ofBitVec ((restrictMem sc s.mem).read8 (s.pc + BitVec.ofNat 64 o)) = _
  rw [restricted_read8]

private theorem access_lift (sc : BorrowScope) (s : CPU) (a : Access)
    (granted : a.permitted (restrictMem sc s.mem) = true) : a.permitted s.mem = true := by
  have rights := permitted_access_borrow (restricted_scope sc s.mem) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, sc.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, sc.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, sc.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem restore_poly {sc : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {small output : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay bytes base small ops events output) (actual : CPU) (entered : small = view sc actual) :
    ∃ out, Replay bytes base actual ops events out ∧ output = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, entered, fun _ _ => rfl⟩
  | @step small out op code events fetched granted _ ih =>
    subst small
    have accesses : op.accesses (view sc actual) = op.accesses actual :=
      accesses_view sc (.core op) actual
    rw [accesses, view_mem] at granted
    rw [poly_fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => access_lift sc actual a (List.all_eq_true.mp granted a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual)
      (step_view sc (.core op) actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope sc actual.mem) a (List.all_eq_true.mp granted a h)
    rw [accesses]
    exact ⟨final, .step fetched broadened replay, same,
      fun p away => (untouched p away).trans (op_frame sc actual (.core op) rights p away)⟩

private theorem flag_view (sc : BorrowScope) (s : CPU) :
    flagOp.step (view sc s) = view sc (flagOp.step s) := by
  cases s
  rfl

private theorem LinkedRun.restore {base : Addr} {sc : BorrowScope} {s t : CPU} {events : List (List Access)}
    (path : LinkedRun base s events t) (actual : CPU) (entered : s = view sc actual) :
    ∃ out, LinkedRun base actual events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | done => exact ⟨actual, .done _, entered, fun _ _ => rfl⟩
  | segment poly part _ ih =>
    obtain ⟨mid, first, same, frame⟩ := restore_poly part actual entered
    obtain ⟨out, rest, endpoint, outside⟩ := ih mid same
    exact ⟨out, .segment poly first rest, endpoint, fun p away => (outside p away).trans (frame p away)⟩
  | flag pc _ ih =>
    obtain ⟨out, rest, endpoint, outside⟩ := ih (flagOp.step actual) (by rw [entered, flag_view])
    rw [entered] at pc ⊢
    exact ⟨out, .flag pc rest, endpoint, outside⟩

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  SailRun env.schedule 0 env.reference c.cpu seen out.2 out.1 ∧ StateAgrees out.2 out.1 ∧
    SystemRegistersAgree env.reference out.2

structure Result {base : Addr} (c : AmbientInvocation base) (s : CPU) : Prop where
  value : s.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : s.reg 10#5 = 0#64
  returns : s.pc = c.cpu.reg 1#5
  stack : s.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, s.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), s.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
private theorem run_checked {base : Addr} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out middle last lo hi, Path (clipped c) middle last lo hi ∧
      SailExecution c env (events (clipped c) middle last lo hi) out ∧
      (events (clipped c) middle last lo hi).length ≤ stepBound ∧ Result c out.1 ∧
      Allowed (scope base c.cpu) (events (clipped c) middle last lo hi) := by
  let d := clipped c
  obtain ⟨middle, last, lo, hi, path⟩ := native_path d
  have allowed := path.linked.allowed d d.permissions
  obtain ⟨serial, actual, projected, frame⟩ := path.linked.restore (sc := scope base c.cpu) c.cpu rfl
  obtain ⟨final, machine, schedule, held⟩ := actual.to_sail env.start 0 allowed
  have reg (r : Reg) : final.reg r = (finished last).reg r := by
    rw [projected, view_register]
    simp only [CPU.reg, held.agrees.registers]
  have returns : (finished last).pc = final.pc := by
    rw [projected]
    exact held.agrees.pc
  have word : final.mem.read64 (outputRegion c.cpu).base = serial.mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (held.agrees.memory _ (.inr (.inl (caller_region_contains_offset _ c.outputValid i.val i.isLt)))).symm
  have value := path.result.value
  change (finished last).mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs (view (scope base c.cpu) c.cpu).mem (coefficient c.cpu false).base).bytes
      (readLimbs (view (scope base c.cpu) c.cpu).mem (coefficient c.cpu true).base).bytes at value
  rw [projected, view_mem, restricted_read64, readLimbs_view, readLimbs_view] at value
  exact ⟨(final, machine), middle, last, lo, hi, path, ⟨schedule, held.native, held.system⟩, path.bounded,
    ⟨word.trans value, (reg _).trans path.result.statusCode, returns.symm.trans path.result.returns,
      (reg _).trans path.result.stack, fun i => (reg _).trans (path.result.saved i),
      fun r present => (reg _).trans (path.fixed r present),
      fun p hp outside => (held.agrees.memory p hp).symm.trans (frame p outside)⟩, allowed⟩

structure SerialCall {base : Addr} (c : AmbientInvocation base)
    (ev : List (List Access)) (out : CPU) : Prop where
  run : LinkedRun base c.cpu ev out
  result : Result c out
  outside : ∀ p, ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
private theorem serial_call {base : Addr} (c : AmbientInvocation base)
    {middle last : CPU} {lo hi : List (List Access)} (path : Path (clipped c) middle last lo hi) :
    ∃ out, SerialCall c (events (clipped c) middle last lo hi) out := by
  obtain ⟨out, actual, projected, frame⟩ := path.linked.restore (sc := scope base c.cpu) c.cpu rfl
  have reg (r : Reg) : out.reg r = (finished last).reg r := by rw [projected,view_register]
  have pc : out.pc = (finished last).pc := by rw [projected]; rfl
  have value := path.result.value
  change (finished last).mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs (view (scope base c.cpu) c.cpu).mem (coefficient c.cpu false).base).bytes
      (readLimbs (view (scope base c.cpu) c.cpu).mem (coefficient c.cpu true).base).bytes at value
  rw [projected, view_mem, restricted_read64, readLimbs_view, readLimbs_view] at value
  exact ⟨out,actual,⟨value,(reg _).trans path.result.statusCode,pc.trans path.result.returns,
    (reg _).trans path.result.stack,fun i => (reg _).trans (path.result.saved i),
    fun r present => (reg _).trans (path.fixed r present),fun p _ => frame p⟩,frame⟩

set_option maxRecDepth 20000 in
theorem serial_pair {base : Addr} (a b : AmbientInvocation base)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (input : (inputRegion a.cpu).base = (inputRegion b.cpu).base)
    (output : (outputRegion a.cpu).base = (outputRegion b.cpu).base)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) :
    ∃ ev s t, ev.length ≤ stepBound ∧ SerialCall a ev s ∧ SerialCall b ev t := by
  obtain ⟨_,_,_,_,pa⟩ := native_path (clipped a)
  obtain ⟨_,_,_,_,pb⟩ := native_path (clipped b)
  have agree := public_trace ⟨stack,input,output,link⟩ pa pb
  obtain ⟨s,left⟩ := serial_call a pa
  obtain ⟨t,right⟩ := serial_call b pb
  rw [← agree] at right
  exact ⟨_,s,t,pa.bounded,left,right⟩

#print axioms serial_pair

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => SamePublic (clipped a) (clipped b)

namespace bls_fp2_sgn0

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, _, _, _, _, _, run, bound, result, allowed⟩ := run_checked c env
    exact ⟨out, _, run, bound, result, fun e seen event member => by
      obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
      exact allowed e seen a inside⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, _, _, _, _, left, runA, _, _, _⟩ := run_checked a envA
    obtain ⟨outB, _, _, _, _, right, runB, _, _, _⟩ := run_checked b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sgn0
end Crypto.BlsFp2Sgn0.RISCV64
