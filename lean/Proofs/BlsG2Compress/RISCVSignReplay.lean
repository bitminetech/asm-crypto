import Proofs.BlsG2Compress.RISCVSignCall
import Proofs.BlsG2Compress.RISCVLeafSail

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_mem view_register restricted_read64)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

local notation "Sign" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.Invocation
local notation "SignRun" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.LinkedRun
local notation "signScope" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.scope
local notation "signInput" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.outputRegion
local notation "component" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient

set_option maxRecDepth 14000 in
theorem restore_sign {base : Addr} {grants : BorrowScope} {narrowStart narrowEnd actual : CPU}
    {events : List (List Access)} (run : SignRun (Callee.signBit.base base) narrowStart events narrowEnd)
    (project : narrowStart = view grants actual) :
    ∃ out, SignRun (Callee.signBit.base base) actual events out ∧
      narrowEnd = view grants out ∧ ∀ p, ¬grants.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction run generalizing actual with
  | done =>
    exact ⟨actual, .done _, project, fun _ _ => rfl⟩
  | segment start _ ih =>
    obtain ⟨middle, first, mid, keepFirst⟩ := restore_replay start actual project
    obtain ⟨out, rest, final, keepRest⟩ := ih mid
    exact ⟨out, .segment first rest, final, fun p away => (keepRest p away).trans (keepFirst p away)⟩

theorem SignRun.context {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (run : SignRun (Callee.signBit.base base) s events t) (ctx : Context c s) : Context c t := by
  induction run with
  | done => exact ctx
  | segment first _ ih => exact ih (ctx.advancePoly first)

set_option maxRecDepth 16000 in
theorem SignRun.retire {base : Addr} {c : Invocation base} {s t current : CPU}
    {events : List (List Access)} (run : SignRun (Callee.signBit.base base) s events t)
    (ctx : Context c s) (env : c.Environment) (tick : Nat)
    (same : BorrowAgreement (scope base c.cpu).protected s current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ m final, PolySailRun env.schedule tick machine current events m final ∧
      StateAgrees m final ∧ SystemRegistersAgree machine m ∧ BorrowAgreement (scope base c.cpu).protected t final := by
  induction run generalizing current machine tick with
  | done => exact ⟨machine, current, .nil _ _ _, state, (fun _ _ => rfl), same⟩
  | @segment s middle t image ops first rest checked tail ih =>
    obtain ⟨mid, actual, before, midState, midSystem, agreement⟩ :=
      leaf_retire (.sign image) checked ctx env tick same image.valid image.certificate board state
    obtain ⟨last, out, after, lastState, lastSystem, finalAgreement⟩ :=
      ih (ctx.advancePoly checked) (tick + first.length) agreement (board.of_system midSystem) midState
    exact ⟨last, out, before.append after, lastState, midSystem.trans lastSystem, finalAgreement⟩

structure SignResult {base : Addr} (c : Invocation base) (before out : CPU) : Prop where
  cursor : Cursor base c.cpu out 100
  mask : out.reg 19#5 = before.reg 19#5
  sign : out.mem.read64 (signArea c.cpu).base = BitVec.ofNat 64
    (EthLib.Cryptography.Bls.Fp2.signBit (Crypto.BlsG2Affine.decode (point c.cpu)).toAffine.2).toNat
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = before.reg r
  unchanged : ∀ p, ¬(signWork c.cpu).Contains p → ¬(signArea c.cpu).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5200000 in
theorem sign_result {base : Addr} (c : Invocation base) {before s t out : CPU}
    {a b p l q r : List (List Access)} (cur : Cursor base c.cpu before 92)
    (ctx : Context c (signEntry before))
    (canonical : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate (signEntry before) (affineY c.cpu).base))
    (value : Crypto.BlsFp2SignBit.reference (readCoordinate before (affineY c.cpu).base).c0
      (readCoordinate before (affineY c.cpu).base).c1 = BitVec.ofNat 64
      (EthLib.Cryptography.Bls.Fp2.signBit (Crypto.BlsG2Affine.decode (point c.cpu)).toAffine.2).toNat)
    (path : Crypto.BlsFp2SignBit.RISCV64.StandardCall.Path (signInvocation (sign_geometry c cur) ctx canonical) s t a b p l q r)
    (viewOut : Crypto.BlsFp2SignBit.RISCV64.StandardCall.finished t =
      view (signScope (Callee.signBit.base base) (signEntry before)) out)
    (keep : ∀ p, ¬(signScope (Callee.signBit.base base) (signEntry before)).exclusive p →
      out.mem.cells p = (signEntry before).mem.cells p) : SignResult c before out := by
  have geo := sign_geometry c cur
  have enter := enter_effect .signBit base before cur.pc
  have viewIn := signInvocation_cpu geo ctx canonical
  have pc := path.result.pc
  have sp := path.result.sp
  have saved := path.result.saved
  have fixed := path.fixed
  have word := path.result.word
  rw [viewOut, viewIn] at pc sp saved fixed word
  have low : (component (signEntry before) false).base = (affineY c.cpu).base := by
    change (signInput (signEntry before)).base + 0#64 = _
    rw [BitVec.add_zero, geo.input]
  have high : (component (signEntry before) true).base = (affineY c.cpu).base + 48#64 := by
    change (signInput (signEntry before)).base + 48#64 = _
    rw [geo.input]
  have actualWord :
      out.mem.read64 (signArea c.cpu).base =
        Crypto.BlsFp2SignBit.reference (readCoordinate before (affineY c.cpu).base).c0
          (readCoordinate before (affineY c.cpu).base).c1 := by
    change (Crypto.BlsFp6Mul.RISCV64.restrictMem
      (signScope (Callee.signBit.base base) (signEntry before)) out.mem).read64 (signOutput (signEntry before)).base =
      Crypto.BlsFp2SignBit.reference
        (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem
          (signScope (Callee.signBit.base base) (signEntry before)) (signEntry before).mem)
          (component (signEntry before) false).base).bytes
        (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem
          (signScope (Callee.signBit.base base) (signEntry before)) (signEntry before).mem)
          (component (signEntry before) true).base).bytes at word
    rw [restricted_read64, geo.output, read_limbs_view, read_limbs_view, low, high,
      show (signEntry before).mem = before.mem from enter.memory] at word
    exact word
  refine ⟨⟨pc.trans geo.returnAddress, sp.trans geo.sp, ?_, ?_⟩, ?_, actualWord.trans value, ?_, ?_⟩
  · exact (saved 2).trans (enter.input.trans cur.input)
  · exact (saved 3).trans (enter.output.trans cur.output)
  · exact (saved 4).trans enter.mask
  · intro reg member
    exact (fixed reg member).trans (outer_call_fixed .signBit before reg member)
  · intro address noStack noOutput
    have away : ¬(signScope (Callee.signBit.base base) (signEntry before)).exclusive address := by
      rintro (output | stack)
      · exact noOutput (geo.output ▸ output)
      · exact noStack (geo.stack ▸ stack)
    exact (keep address away).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells address) enter.memory)

end Crypto.BlsG2Compress.RISCV64
