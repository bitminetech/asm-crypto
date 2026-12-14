import Proofs.BlsFp12CyclotomicPow.ARMSquare

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg readFp6_view)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)
open EthLib.Cryptography.Bls (Fp12)

theorem element_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    element (view scope s).mem p = element s.mem p := by
  simp only [element, view_mem, readFp6_view]

theorem values_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    values (view scope s).mem p = values s.mem p := by
  simp only [values, view_mem, readFp6_view]

structure PlatformFrame (s out : Arm64.State) : Prop where
  register : out.readReg64 .x18 = s.readReg64 .x18
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  thread : out.tpidrEl0 = s.tpidrEl0

theorem PlatformFrame.trans {s t out : Arm64.State} (head : PlatformFrame s t) (tail : PlatformFrame t out) :
    PlatformFrame s out :=
  ⟨tail.register.trans head.register, tail.vectors.trans head.vectors,
    tail.fpsr.trans head.fpsr, tail.thread.trans head.thread⟩

theorem platform_of_frame {s : Arm64.State} {ops : List Arm64.Instr}
    (keep : Nat → Bool) (tracked : keep 18 = true)
    (safe : ops.all (Crypto.AES128CTR.ARM64.preservesRegisters keep) = true) :
    PlatformFrame s (runDecoded ops s) :=
  let frame := Crypto.AES128CTR.ARM64.decoded_register_frame keep ops s safe
  ⟨frame.regs 18#5 tracked, frame.vectors, frame.fpsr, frame.threadPointer⟩

structure CallReturn (s out : Arm64.State) : Prop where
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  live : out.status = .Running
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
    out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0

def SavesFrame {base : Word} (c : Invocation base) (s out : Arm64.State) : Prop :=
  ∀ p, (saveArea c.cpu).Contains p → out.mem.cells p = s.mem.cells p

theorem SavesFrame.trans {base : Word} {c : Invocation base} {s t out : Arm64.State}
    (one : SavesFrame c s t) (two : SavesFrame c t out) : SavesFrame c s out :=
  fun p inside => (two p inside).trans (one p inside)

theorem SavesFrame.of_memory {base : Word} {c : Invocation base} {s out : Arm64.State}
    (eq : out.mem = s.mem) : SavesFrame c s out :=
  fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) eq

open Crypto.ARM64.Linked (LinkedExecution) in
theorem same_stop {I : Type} {program : I → Arm64.Program} {s a b : Arm64.State}
    {x y : List InstructionObservation} {stop : Word}
    (p : Crypto.ARM64.Linked.LinkedExecution program s x a) (q : Crypto.ARM64.Linked.LinkedExecution program s y b)
    (pa : a.pc = stop) (pb : b.pc = stop) (outside : ∀ i, (program i).fetch stop = none) :
    x = y := by
  induction p generalizing y b with
  | nil =>
    cases q with
    | nil => rfl
    | step _ _ f _ _ => rw [pa, outside] at f; contradiction
  | step _ _ f h _ ih =>
    cases q with
    | nil => rw [pb, outside] at f; contradiction
    | step _ _ _ other tail =>
      unfold Arm64.Program.fetchMem at h other
      split at h
      · contradiction
      split at other
      · contradiction
      cases Option.some.inj (h.symm.trans other)
      exact congrArg _ (ih tail pa pb)

theorem fetch_outside (prog : Arm64.Program) (pc : Word)
    (far : prog.code.length ≤ (pc - prog.base).toNat) : prog.fetch pc = none := by
  unfold Arm64.Program.fetch Arm64.Program.readWordOff
  rw [List.drop_eq_nil_of_le far]
  split <;> simp

theorem abi_return {s t : Arm64.State} (ret : t.pc = s.readReg64 .lr)
    (live : t.status = .Running) (h : ModeledCPUABI s t) : CallReturn s t := by
  have saved (i : Fin 13) := congrFun h.nonvolatile i
  refine ⟨ret, h.stack, live, ?_, saved 0, h.vectors, h.fpsr, h.threadPointer⟩
  intro i
  have covers : ∀ i : Fin 12, ∃ j : Fin 13,
      savedRegister i.val = .gpr (BitVec.ofNat 5 (18 + j.val)) := by decide +kernel
  obtain ⟨j, eq⟩ := covers i
  rw [eq]
  exact saved j

open Crypto.BlsFp12CyclotomicSquareStandard.ARM64 (imageAt codeArea)
private theorem product_size (a : Word) :
    (Crypto.BlsFp2MulStandard.ARM64.image a).code.length = 4720 := by
  have frozen : (Crypto.BlsFp2MulStandard.ARM64.image a).code =
      (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code := by
    unfold Crypto.BlsFp2MulStandard.ARM64.image
    simp only [Crypto.HMACSHA256.ARM64.programAt]
  rw [frozen]
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem square_extent (base : Word) (i : BlsFp12CyclotomicSquareStandard.ARM64.Image) :
    (imageAt base i).base = (codeArea base i).base ∧
    (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | multiply =>
    refine ⟨rfl, ?_⟩
    simp only [imageAt, codeArea, Crypto.BlsFp2MulStandard.ARM64.codeRegion, product_size, le_refl]
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | add j | subtract j | nonresidue j =>
    cases j <;> exact ⟨rfl, le_of_eq rfl⟩

theorem cancel_base (a b c : Word) : a + b - (a + c) = b - c := by bv_omega

set_option maxHeartbeats 7000000 in
theorem square_stop (base : Word) (i : BlsFp12CyclotomicSquareStandard.ARM64.Image) :
    (imageAt (squareBase base) i).fetch (base + 280#64) = none := by
  apply fetch_outside
  obtain ⟨loc, len⟩ := square_extent (squareBase base) i
  rw [loc]
  apply Nat.le_trans len
  cases i <;> try (rename_i k; cases k)
  all_goals
    simp only [codeArea, squareBase, arm64SquareDelta,
      BlsFp12CyclotomicSquareStandard.ARM64.childBase, BlsFp2MulStandard.ARM64.codeRegion,
      BlsFp2AddStandard.ARM64.wrapperRegion, BlsFp2AddStandard.ARM64.scalarRegion,
      BlsFp2SubStandard.ARM64.wrapperRegion, BlsFp2SubStandard.ARM64.scalarRegion,
      BlsFp2MulNrStandard.ARM64.wrapperRegion, BlsFp2MulNrStandard.ARM64.scalarRegion]
    simp only [BlsFp2AddStandard.ARM64.scalarBase, BlsFp2SubStandard.ARM64.scalarBase,
      BlsFp2MulNrStandard.ARM64.scalarBase, Crypto.BlsFpAdd.ARM64.Standard.imageRegion,
      Crypto.BlsFpSub.ARM64.Standard.imageRegion, BitVec.add_assoc, cancel_base, Bool.false_eq_true, if_true, if_false]
    decide +kernel


structure SquareTranscript (base : Word) (s out : Arm64.State) (events : List InstructionObservation) : Prop where
  run : Crypto.ARM64.Linked.LinkedExecution (imageAt (squareBase base)) s events out
  bound : events.length ≤ BlsFp12CyclotomicSquareStandard.ARM64.instructionBound
  returns : out.pc = base + 280#64

theorem square_trace_unique {base : Word}
    (c d : BlsFp12CyclotomicSquareStandard.ARM64.Invocation (squareBase base))
    (same : BlsFp12CyclotomicSquareStandard.ARM64.SamePublic c.cpu d.cpu)
    (link : c.cpu.readReg64 .lr = base + 280#64)
    {u v : Arm64.State} {a b : List InstructionObservation}
    (one : Crypto.ARM64.Linked.LinkedExecution (imageAt (squareBase base)) c.cpu a u)
    (two : Crypto.ARM64.Linked.LinkedExecution (imageAt (squareBase base)) d.cpu b v)
    (r : u.pc = base + 280#64) (t : v.pc = base + 280#64) : a = b := by
  obtain ⟨_, _, _, _, l, h, outL, outR⟩ := BlsFp12CyclotomicSquareStandard.ARM64.paired c d same
  exact (same_stop one l r (outL.returns.trans link) (square_stop base)).trans
    (same_stop two h t (outR.returns.trans (same.lr.symm.trans link)) (square_stop base)).symm

open Crypto.BlsFp12CyclotomicSquareStandard.ARM64 (inputValue outputValue outputArea)

theorem run_square {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : SquareReady c s) (a : Fp12)
    (acc : values s.mem (resultRegion c.cpu).base = fromFp12 a) (subgroup : InSubgroup a) :
    ∃ out events, LinkedExecution base s events out ∧ CallReturn s out ∧ SavesFrame c s out ∧
      values out.mem (scratch c.cpu).base = fromFp12 a.cyclotomicSquare ∧
      (∀ p, (resultRegion c.cpu).Contains p → out.mem.cells p = s.mem.cells p) ∧
      ∃ child : BlsFp12CyclotomicSquareStandard.ARM64.Invocation (squareBase base),
        child.cpu = s ∧ SquareTranscript base s out events := by
  let child := square_invocation c ctx ready (values_canonical _ _ a acc)
  have declared : child.cpu = s := rfl
  obtain ⟨out, _, events, bound, path, _, result, _⟩ :=
    BlsFp12CyclotomicSquareStandard.ARM64.paired child child ⟨rfl, rfl, rfl, rfl⟩
  have input : BlsFp12CyclotomicSquareStandard.decode (inputValue child.cpu) = a := by
    rw [← ready.src] at acc
    exact values_recover _ _ a acc
  have value := result.value
  rw [BlsFp12CyclotomicSquareStandard.reference, input] at value
  have output : outputArea child.cpu = scratch c.cpu := by
    change (⟨s.readReg64 .x1,576⟩ : Region) = _
    rw [ready.dst]
    rfl
  have ret := abi_return result.returns result.live result.abi
  rw [declared] at ret path
  refine ⟨out, events, lift_square path, ret, ?_, ?_, ?_, child, declared,
    ⟨path, bound, ret.pc.trans ready.link⟩⟩
  · intro p h
    apply result.outside
    · rw [output]
      exact fun hs => BlsFp12Conjugate.slices_disjoint _ 2992 576 3568 96 c.stackValid
        (by decide) (by change _ ≤ 3664; decide) (by decide) (by decide) p ⟨hs, h⟩
    · rw [declared, square_stack ready]
      exact fun hs => BlsFp12Conjugate.slices_disjoint _ 1248 1744 3568 96 c.stackValid
        (by decide) (by change _ ≤ 3664; decide) (by decide) (by decide) p ⟨hs, h⟩
  · change values out.mem (s.readReg64 .x1) = _ at value
    rwa [ready.dst] at value
  · intro p h
    apply result.outside
    · rw [output]
      exact fun hs => c.stackResult p ⟨scratch_inside c p hs, h⟩
    · rw [declared]
      exact fun hs => c.stackResult p ⟨square_stack_inside c ready.stack p hs, h⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
