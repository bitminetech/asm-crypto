import Proofs.BlsFp2Sqrt.RISCVInverseStage

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length runDecoded run_keeps_register linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp)

def candidate (s : CPU) : Fp := BlsFp2Sqrt.power (deltaInput s)
def swapRoot (s : CPU) : Bool := !((candidate s * candidate s).beq (deltaInput s))

structure CandidateComputed {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base+226#64
  context : Context c s
  pointers : Pointers c s
  input : BodyMemory c s
  tag : s.reg 19 = normTag c.cpu
  delta : workspace c.cpu s 1 = fromFp (deltaInput c.cpu)
  root : workspace c.cpu s 2 = fromFp (candidate c.cpu)
  square : workspace c.cpu s 0 = fromFp (candidate c.cpu * candidate c.cpu)

private theorem power_preserve {base : Addr} {c : Invocation base} {s out : CPU}
    (entry : AtCall c 7 s) (v : SqrtPowerResult c 2 (entered 7 s) out) (canon : workspace c.cpu s 1 < modulus) :
    ∀ p, ¬(powerFrame c.cpu).Contains p → ¬(slot c.cpu 2).Contains p → out.mem.cells p = s.mem.cells p := by
  have regs := enter_effect c 7 s entry.pc entry.pointers
  have place := delta_power_at regs (by simpa only [workspace, regs.memory] using canon)
  exact fun p frame dest =>
    (v.result.frame p (fun h => frame (power_frame place ▸ h)) (fun h => dest (place.result ▸ h))).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) regs.memory)

set_option maxRecDepth 18000 in
theorem candidate_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : DeltaReady c s) (b : DeltaReady d t) :
    ∃ x y events, events.length ≤ 504000 ∧ Native c s events x ∧ Native d t events y ∧ CandidateComputed c x ∧ CandidateComputed d y := by
  obtain ⟨s1,t1,pow,powCount,pathS,pathT,pcS,pcT,vS,vT⟩ :=
    power_stage pub ⟨.inr ⟨rfl,rfl⟩⟩ a.ready b.ready (reduced a.numeric) (reduced b.numeric)
  have pow_value {k : Invocation base} {before after : CPU} (delta : DeltaReady k before)
      (facts : SqrtPowerResult k 2 (entered 7 before) after) :
      workspace k.cpu after 2 = fromFp (candidate k.cpu) := by
    have entry := enter_effect k 7 before delta.ready.pc delta.ready.pointers
    have value : workspace k.cpu after 2 =
        fromFp (BlsFp2Sqrt.power (toFp (workspace k.cpu (entered 7 before) 1))) := facts.output
    rw [value, workspace, entry.memory]
    change fromFp (BlsFp2Sqrt.power (toFp (workspace k.cpu before 1))) = _
    rw [delta.numeric, roundtrip]
    rfl
  have rS := pow_value a vS
  have rT := pow_value b vT
  have nextS : AtCall c 8 s1 := ⟨pcS,vS.pointers,vS.context⟩
  have nextT : AtCall d 8 t1 := ⟨pcT,vT.pointers,vT.context⟩
  have rightS : scalarRight c 8 s1 < modulus := reduced rS
  have rightT : scalarRight d 8 t1 < modulus := reduced rT
  obtain ⟨x,y,sq,sqCount,sqS,sqT,zS,zT⟩ := multiply_wrapper pub rfl nextS nextT rightS rightT
  have finish {k : Invocation base} {before middle after : CPU} (h : DeltaReady k before)
      (f : SqrtPowerResult k 2 (entered 7 before) middle)
      (z : ScalarUpdated k 8 middle after (BlsFpMul.referenceValue (scalarLeft k 8 middle) (scalarRight k 8 middle))) :
      CandidateComputed k after := by
    have tag := (f.result.saved 4).trans ((invoke_kept 7 before 19 (by decide)).trans h.tag)
    have frame := power_preserve h.ready f (reduced h.numeric)
    have input : BodyMemory k middle :=
      ⟨fun p held => (frame p (fun w => k.stackInput p ⟨pow_frame_inside k p w, held⟩)
        (fun w => k.stackInput p ⟨slot_inside k 2 w, held⟩)).trans (h.input.input p held),
        fun p child slots => (frame p (fun w => child (power_inside_child k p w)) (slots 2)).trans
          (h.input.frame p child slots)⟩
    have unmoved : workspace k.cpu middle 1 = workspace k.cpu before 1 := keep_workspace 1
      (fun p held => frame p (fun v => pow_stack_separate k 1 p ⟨v,held⟩)
        (fun v => distinct_slots k (show (2 : Fin 4) ≠ 1 by decide) p ⟨v,held⟩))
    have root := pow_value h f
    have square : workspace k.cpu after 0 = BlsFpMul.referenceValue (workspace k.cpu middle 2) (workspace k.cpu middle 2) :=
      z.result
    rw [root, mul_value] at square
    exact ⟨z.pc, z.context, z.pointers, z.input input, (z.kept 19 (by decide)).trans tag,
      (z.slot 1 (by decide)).trans (unmoved.trans h.numeric), (z.slot 2 (by decide)).trans root, square⟩
  refine ⟨x,y,_,?_,.append pathS sqS,.append pathT sqT,finish a vS zS,finish b vT zT⟩
  rw [List.length_append, sqCount]
  have aCount : (invokeCode 7).length + BlsFpPow.RISCV64.Standard.instructionBound ≤ 501000 := by decide +kernel
  have bCount : (invokeCode 8).length + BlsFp2Inverse.RISCV64.mulCode.length ≤ 3000 := by decide +kernel
  omega

structure Oriented {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  next : AtCall c 9 s
  input : BodyMemory c s
  tag : s.reg 19 = normTag c.cpu
  swap : s.reg 8 = mask (swapRoot c.cpu)
  root : workspace c.cpu s 2 = fromFp (candidate c.cpu)

private theorem swap_run {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (pc : s.pc = base+250#64) :
    Replay riscvInstructions base s (observations swapMask s) (runDecoded swapMask s) :=
  fragment_replay flag_image.2.2 pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper) ⟨rfl,rfl,trivial⟩

theorem orient_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : CandidateComputed c s) (b : CandidateComputed d t) :
    ∃ x y events, events.length = 54 ∧ Native c s events x ∧ Native d t events y ∧ Oriented c x ∧ Oriented d y := by
  obtain ⟨u,v,first,count,pathU,pathV,resU,resV⟩ :=
    compare_stage pub false a.pc b.pc a.pointers b.pointers a.context b.context
  have pcU : u.pc = base+250#64 := resU.pc
  have pcV : v.pc = base+250#64 := resV.pc
  have runU := swap_run resU.context pcU
  have runV := swap_run resV.context pcV
  have finish {k : Invocation base} {before stage : CPU} (input : CandidateComputed k before)
      (cnd : ComparedStage k false before stage) :
      Oriented k (runDecoded swapMask stage) := by
    let out := runDecoded swapMask stage
    have unchanged : out.mem = stage.mem := rfl
    have mem : out.mem = before.mem := unchanged.trans cnd.memory
    have pc : out.pc = stage.pc+8#64 := linear_run_pc _ _ (by decide +kernel)
    have next : out.pc = base + BitVec.ofNat 64 (site 9).start := by
      rw [pc, cnd.pc, BitVec.add_assoc]; rfl
    have saved (r : Reg) (keep : r ∈ ([2,9,18,19,21] : List Reg)) : out.reg r = stage.reg r := by
      have valid : ∀ r ∈ ([2,9,18,19,21] : List Reg), ∀ i ∈ swapMask, i.registerTarget ≠ some r := by decide +kernel
      exact run_keeps_register _ _ _ (valid r keep)
    have eq := cnd.equal
    change stage.reg 15#5 = 0#64 ↔ workspace k.cpu before 0 = workspace k.cpu before 1 at eq
    rw [input.square, input.delta, equal_value] at eq
    have sw : (stage.reg 15#5 == 0) = (candidate k.cpu*candidate k.cpu).beq (deltaInput k.cpu) :=
      Bool.eq_iff_iff.mpr ⟨fun h => eq.mp (beq_iff_eq.mp h), fun h => beq_iff_eq.mpr (eq.mpr h)⟩
    have result := swap_mask_value stage
    rw [sw] at result
    refine ⟨⟨next, ⟨(saved 2 (by decide)).trans cnd.pointers.work,
      (saved 18 (by decide)).trans cnd.pointers.input, (saved 9 (by decide)).trans cnd.pointers.output,
      (saved 21 (by decide)).trans cnd.pointers.exponent⟩, cnd.context.advance (swap_run cnd.context cnd.pc)⟩,
      ⟨fun p h => (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans (input.input.input p h),
        fun p child slots => (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans (input.input.frame p child slots)⟩,
      (saved 19 (by decide)).trans ((cnd.preserved 19 (by decide)).trans input.tag), result, ?_⟩
    rw [workspace, mem]
    exact input.root
  have eq : observations swapMask u = observations swapMask v :=
    sized_phase_public (show sizedPhaseChecked 48 [] [] swapMask = true by decide +kernel)
      (by decide +kernel) (pcU.trans pcV.symm) (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have lastU : Native c u _ _ := .segment (i := .wrapper) resU.context.mapped resU.context.scopePermissions wrapper_sail runU
  have lastV : Native d v _ _ := .segment (i := .wrapper) resV.context.mapped resV.context.scopePermissions wrapper_sail runV
  rw [← eq] at lastV
  refine ⟨_,_,_,?_,.append pathU lastU,.append pathV lastV,finish a resU,finish b resV⟩
  rw [List.length_append, observations_length, count]
  rfl

end Crypto.BlsFp2Sqrt.RISCV64
