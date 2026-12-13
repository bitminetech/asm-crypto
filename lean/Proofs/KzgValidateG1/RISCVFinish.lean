import Proofs.KzgValidateG1.RISCVRun
import Proofs.KzgValidateG1.RISCVInfinity
import Proofs.BlsKeyValidate.RISCVSerial

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Region BorrowScope AccessEvent CallAccess)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg callerInput callerOutput)
open Crypto.BlsFp12Conjugate (copiedRegion words_agree)
open Crypto.ARM64.Imported (canExec_cells_eq)

def status (bytes : BlsFpNeg.FieldElement) : Addr := if (reference bytes).isSome then 0 else 5

structure Result (base : Addr) (s out : CPU) : Prop where
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = s.reg slot.register
  gp : out.reg 3#5 = s.reg 3#5
  tp : out.reg 4#5 = s.reg 4#5
  status : out.reg 10#5 = status (callerBytes s)
  point : ∀ p, reference (callerBytes s) = some p → readPoint out.mem (s.reg 11#5) = p
  frame : ∀ p, (scopeAt base s).protected p → ¬(fullStack s).Contains p →
    (reference (callerBytes s) = none ∨ ¬(output s).Contains p) → out.mem.cells p = s.mem.cells p

theorem readPoint_eq {base : Addr} {s : CPU} (r : Resources base s) {m n : Arm64.Memory}
    (same : ∀ p, (output s).Contains p → m.cells p = n.cells p) :
    readPoint m (s.reg 11#5) = readPoint n (s.reg 11#5) := by
  have words (off : Nat) (inside : off + 48 ≤ 144) :
      readWords m (s.reg 11#5 + BitVec.ofNat 64 off) = readWords n (s.reg 11#5 + BitVec.ofNat 64 off) := by
    have valid := BlsFp12Conjugate.slice_valid (output s) off 48 r.outputValid inside (by decide)
    exact words_agree _ _ valid (fun p h => same p (BlsFp12Conjugate.slice_inside _ off 48 r.outputValid inside (by decide) p h))
  have first : readWords m (s.reg 11#5) = readWords n (s.reg 11#5) := by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using words 0 (by decide)
  have second := words 48 (by decide)
  have third := words 96 (by decide)
  unfold readPoint
  rw [first, second, third]

theorem ready_after {base : Addr} {s t : CPU} (r : Resources base s)
    (code : ∀ p, (wrapperArea base).Contains p → t.mem.cells p = s.mem.cells p)
    (grants : ∀ p, (scopeAt base s).protected p → t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)) :
    Ready r t := by
  let still : MemorySchedule (scopeAt base s).protected := BlsKeyValidate.RISCV64.stationary _
  have image : ScheduledCode still Image.riscvInstructions base t := r.scheduleCode code
  exact ⟨image.place.executable, fun p h => (grants p (.inl (.inr (.inr (.inr (.inr h)))))).2 (r.readInput p h),
    fun p h => (grants p (.inl (.inl (.inr h)))).2 (r.readLiteral p h),
    fun p h => (grants p (.inr (.inl h))).2 (r.readStack p h),
    fun p h => (grants p (.inr (.inl h))).1.trans (r.writeStack p h),
    fun p h => (grants p (.inr (.inr h))).1.trans (r.writeOutput p h)⟩

theorem finish_scheduled {base : Addr} {s t : CPU} (r : Resources base s)
    {env : MemorySchedule (scopeAt base s).protected} {tick : Nat} {m : Machine} {off : Nat}
    (side : off = 198 ∨ off = 236) (pc : t.pc = base + BitVec.ofNat 64 off)
    (sp : t.reg 2#5 = savedBase s) (same : Saved s t)
    (ready : Ready r t) (code : ∀ p, (wrapperArea base).Contains p → t.mem.cells p = s.mem.cells p)
    (board : ScalarBoard m) (state : StateAgrees m t)
    (gp : t.reg 3#5 = s.reg 3#5) (tp : t.reg 4#5 = s.reg 4#5)
    (statusAt : t.reg 10#5 = status (callerBytes s))
    (point : ∀ p, reference (callerBytes s) = some p → readPoint t.mem (s.reg 11#5) = p)
    (frame : ∀ p, (scopeAt base s).protected p → ¬(fullStack s).Contains p →
      (reference (callerBytes s) = none ∨ ¬(output s).Contains p) → t.mem.cells p = s.mem.cells p) :
    ∃ f out, WrapperPath (scopeAt base s) env tick m t (restoreTrace base off (savedBase s)) f out ∧
      Result base s out := by
  have plan := restore_plan ready side pc sp
  have pure := restored r same sp
  obtain ⟨f,out,actual,agree⟩ := run_plan (env := env) (tick := tick) plan (r.scheduleCode code)
    (BorrowAgreement.refl _ _) r.ram board state
  have cells p (hit : (scopeAt base s).protected p) :
      out.mem.cells p = t.mem.cells p :=
    (agree.memory p hit).symm.trans (congrArg (·.cells p) pure.memory)
  refine ⟨f, out, actual, ⟨agree.pc.symm.trans pure.pc, (native_agree_reg agree _).trans pure.stack,
    fun slot inside => (native_agree_reg agree _).trans (pure.saved slot inside),
    (native_agree_reg agree _).trans (pure.gp.trans gp), (native_agree_reg agree _).trans (pure.tp.trans tp),
    (native_agree_reg agree _).trans (pure.status.trans statusAt), ?_, ?_⟩⟩
  · intro p good
    exact (readPoint_eq r (fun q h => cells q (.inr (.inr h)))).trans (point p good)
  · intro p hold noStack state
    exact (cells p hold).trans (frame p hold noStack state)

end Crypto.KzgValidateG1.RISCV64
