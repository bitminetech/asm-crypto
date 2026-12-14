import Proofs.BlsFp12Frobenius.X86Prepare
import Proofs.BlsFp12Frobenius.ARMConjugateStage
import Proofs.BlsFp2Mul.X86Equal

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event savedReg)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice_inside)

structure CompletedLane (base : Val) (initial before out : Cpu) (i : Fin 6) : Prop where
  pointers : Pointers base initial out i.val
  pc : out.rip = base + 179#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  flow : LaneFlow (input initial) (output initial) (stack initial) i (byteView before.mem) (byteView out.mem)
  spilled : ∀ p, (spill initial).Contains p → (byteView out.mem).cells p = (byteView before.mem).cells p

def multiplyPrepared (s : Cpu) := execute readyMultiply s
def multiplyCalled (base : Val) (s : Cpu) := callState (multiplyPrepared s) (multiplySite base) (base + 179#64)

def productSteps : Nat := 5 + BlsFp2MulStandard.X86_64.traceCount hasADX

structure ProductTrace (base : Val) (c : Invocation base) (start : Cpu) (i : Fin 6) (events : List Event) : Prop where
  applied : MultiplyReady base c.cpu (multiplyCalled base start) i
  prepPc : (multiplyPrepared start).rip = base + 174#64
  prepSp : (multiplyPrepared start).regs.get .rsp = scratch c.cpu
  link : (multiplyCalled base start).mem.readSize .q ((multiplyCalled base start).regs.get .rsp) = base + 179#64
  replay : ∃ mulEvents,
    BlsFp2MulStandard.X86_64.CallObservation hasADX (multiplyCalled base start)
      (childAuthority c.authority (multiplyCalled base start)) mulEvents ∧
    events = observeOps readyMultiply start ++ (Callee.multiply.event (multiplyPrepared start) :: mulEvents)

set_option maxRecDepth 3600 in
private theorem prepare_mul_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (other : r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rdi) : (execute readyMultiply s).regs.get r = s.regs.get r := by
  simp only [readyMultiply, execute, List.foldl_cons, List.foldl_nil, scale]
  rw [step_imulr .q .rsi (.reg .r15) (some 96) live (by decide) rfl]
  dsimp only
  rw [step_add_reg_reg .q .rsi .r12 (by exact live)]
  rw [step_lea .q .rdx {base := some .rbx, index := some .r14} (by exact live) rfl]
  rw [step_lea .q .rdi (fromReg .rsp) (by exact live) rfl]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm other.2.2), Regs.get_set_ne _ _ _ _ (Ne.symm other.2.1),
    Regs.get_set_ne _ _ _ _ (Ne.symm other.1), Regs.get_set_ne _ _ _ _ (Ne.symm other.1)]

private theorem aligned_child {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = scratch c.cpu - 8#64) :
    (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [sp, scratch, BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 160#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide +kernel

attribute [local irreducible] execute

/-- Keep the result proof abstract over the callee's native endpoint. -/
private theorem completed_product {base : Val} (c : Invocation base) {before s called out : Cpu} (i : Fin 6)
    (ready : ScratchLane base c.cpu before s i)
    (applied : MultiplyReady base c.cpu called i)
    (mul : MultiplyEffect called out)
    (sp : called.regs.get .rsp = scratch c.cpu - 8#64)
    (returnSlot : called.mem.readSize .q (called.regs.get .rsp) = base + 179#64)
    (calledFrame : ∀ p : Val, ¬(child c.cpu).Contains p →
      (byteView called.mem).cells p = (byteView s.mem).cells p)
    (calledSaved : ∀ j : Fin 6, called.regs.get (savedReg j) = s.regs.get (savedReg j))
    (conj : readFp2 (byteView called.mem) (scratch c.cpu) = readFp2 (byteView s.mem) (scratch c.cpu)) :
    CompletedLane base c.cpu before out i := by
  have memHere (p : Val) (outside : ¬(child c.cpu).Contains p)
      (dest : ¬(fp2Region (laneAddr (output c.cpu) i)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    have noStack : ¬(BlsFp2MulStandard.X86_64.stackRegion called).Contains p := by
      rw [callee_stack sp]
      exact fun h => outside (slice_inside _ 0 312 (child_valid c) (by change 312 ≤ 320; decide) (by decide) _ h)
    have noDest : ¬(BlsFp2MulStandard.X86_64.outputRegion called).Contains p := by
      simpa only [BlsFp2MulStandard.X86_64.outputRegion, fp2Region, applied.dst] using dest
    exact (mul.frame p noDest noStack).trans (calledFrame p outside)
  have keep (j : Fin 6) : out.regs.get (savedReg j) = s.regs.get (savedReg j) :=
    (mul.saved j).trans (calledSaved j)
  have outPc := mul.returns.trans returnSlot
  have outSp := mul.stack.trans (congrArg (· + 8#64) sp)
  change out.regs.get .rsp = scratch c.cpu - 8#64 + 8#64 at outSp
  rw [BitVec.sub_add_cancel] at outSp
  refine ⟨⟨?_, ?_, ?_, ?_, outSp⟩, outPc, mul.live, mul.status, ?_, ?_⟩
  · exact (keep 0).trans ready.pointers.dst
  · exact (keep 1).trans ready.pointers.src
  · exact (keep 2).trans ready.pointers.factor
  · exact (keep 3).trans ready.pointers.index
  · refine ⟨?_, ?_⟩
    · have result := mul.value
      rw [applied.dst, applied.src, applied.factor, applied.powerValue, conj, ready.value,
        conjugate_words _ ready.canonical] at result
      exact result
    · intro p notStack notDest
      exact (memHere p (fun h => notStack (child_inside c p h)) notDest).trans
        (ready.frame p (fun h => notStack (temporary_inside c p h)) (fun h => notStack (child_inside c p h)))
  · intro p held
    have noChild : ¬(child c.cpu).Contains p := fun hit => child_spill c p ⟨hit, held⟩
    have noTemp : ¬(temporary c.cpu).Contains p := fun hit => temporary_spill c p ⟨hit, held⟩
    have noDest : ¬(fp2Region (laneAddr (output c.cpu) i)).Contains p :=
      fun hit => c.stackOutput p ⟨spill_inside c p held, lane_inside c.outputValid i p hit⟩
    exact (memHere p noChild noDest).trans (ready.frame p noTemp noChild)

private theorem multiply_with_endpoint {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (ready : MultiplyReady base c.cpu s i) :
    ∃ out events, Path base c.authority s events out ∧ MultiplyEffect s out ∧
      BlsFp2MulStandard.X86_64.CallObservation hasADX s
        (childAuthority c.authority s) events := by
  obtain ⟨events, run, effect, trace⟩ := multiply_effect c i ready
  exact ⟨_, events, run, effect, trace⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem product_stage {base : Val} (c : Invocation base) {before s : Cpu} (i : Fin 6)
    (ready : ScratchLane base c.cpu before s i) {priorEvents : List Event}
    (prior : Path base c.authority c.cpu priorEvents s) :
    ∃ out events, Path base c.authority s events out ∧ CompletedLane base c.cpu before out i ∧
      events.length = productSteps ∧ ProductTrace base c s i events := by
  let prepared := execute readyMultiply s
  let called := callState prepared (multiplySite base) (base + 179#64)
  have prep := prepare_multiply s i ready.live ready.degree ready.offset
  have prepLive : prepared.ms = none := prep.2.2.2.2.2.1
  have prepSp : prepared.regs.get .rsp = scratch c.cpu := prep.2.2.2.2.2.2.trans ready.pointers.stack
  have prepPc : prepared.rip = base + 174#64 := by
    change (execute readyMultiply s).rip = _
    rw [prep.2.2.2.1, ready.pc, BitVec.add_assoc]
    rfl
  obtain ⟨prepObs, prepPath, _, prepCount, exactObs⟩ := local_fragment c .prepareMultiply ready.pc
    (prior.loaded c c.placed .wrapper) (prepare_multiply_grants c.authority s) prepLive
  have seen := prior.append prepPath
  have callPath := callee_transfer c .multiply (seen.loaded c c.placed .wrapper) prepLive prepPc prepSp
  have seen := seen.append callPath
  have sp : called.regs.get .rsp = scratch c.cpu - 8#64 :=
    (call_sp (base := base) (callee := .multiply)).trans (congrArg (· - 8#64) prepSp)
  have returnSlot : called.mem.readSize .q (called.regs.get .rsp) = base + 179#64 :=
    call_link (base := base) (s := prepared) (callee := .multiply)
  have tables := seen.tables c (fun _ _ _ => rfl)
  have calledFrame (p : Val) (apart : ¬(child c.cpu).Contains p) :
      (byteView called.mem).cells p = (byteView s.mem).cells p := by
    have held := call_outside c .multiply prepSp p apart
    change (byteView called.mem).cells p = _ at held
    rw [prep.2.2.2.2.1] at held
    exact held
  have conj : readFp2 (byteView called.mem) (scratch c.cpu) =
      readFp2 (byteView s.mem) (scratch c.cpu) := by
    apply BlsFp6Neg.fp2_bytes_agree _ _ (temporary_region c.cpu ▸ temporary_valid c)
    intro p held
    exact calledFrame p (fun hit => temporary_child c p ⟨hit, (temporary_region c.cpu).symm ▸ held⟩)
  have applied : MultiplyReady base c.cpu called i := {
    pc := rfl
    live := prepLive
    src := by
      change (prepared.regs.set .rsp (prepared.regs.get .rsp - 8#64)).get .rdi = _
      rw [Regs.get_set_ne _ _ _ _ (by decide), prep.2.1, ready.pointers.stack]
    dst := by
      change (prepared.regs.set .rsp (prepared.regs.get .rsp - 8#64)).get .rdx = _
      rw [Regs.get_set_ne _ _ _ _ (by decide), prep.1, ready.pointers.dst]
    factor := by
      change (prepared.regs.set .rsp (prepared.regs.get .rsp - 8#64)).get .rsi = _
      rw [Regs.get_set_ne _ _ _ _ (by decide), prep.2.2.1, ready.pointers.factor]
    stack := sp
    stackAligned := aligned_child c sp
    code := seen.loaded c c.placed
    tempCanonical := by rw [conj, ready.value]; exact ARM64.conjugate_canonical _ ready.canonical
    powerValue := TablesStable.factorValue c tables _
    returnCanonical := by rw [returnSlot]; exact c.mulReturn
    modulus := TablesStable.modulusValue c tables
    inverse := TablesStable.inverseValue c tables
  }
  obtain ⟨out, mulObs, mulPath, mul, mulTrace⟩ := multiply_with_endpoint c i applied
  have calledSaved (j : Fin 6) : called.regs.get (savedReg j) = s.regs.get (savedReg j) := by
    have callKeeps : called.regs.get (savedReg j) = prepared.regs.get (savedReg j) := by
      change (prepared.regs.set .rsp (prepared.regs.get .rsp - 8#64)).get (savedReg j) = _
      exact Regs.get_set_ne _ _ _ _ (by fin_cases j <;> decide)
    exact callKeeps.trans (prepare_mul_keeps s ready.live _ (by fin_cases j <;> decide))
  refine ⟨out, _, prepPath.append (callPath.append mulPath),
    completed_product c i ready applied mul sp returnSlot calledFrame calledSaved conj, ?_, ?_⟩
  · have args : Fragment.prepareMultiply.ops.length = 4 := rfl
    simp only [List.length_append, List.length_singleton, prepCount, BlsFp2MulStandard.X86_64.call_length mulTrace,
      args, productSteps]
    omega
  · refine ⟨applied, prepPc, prepSp, returnSlot, mulObs, mulTrace, ?_⟩
    rw [exactObs]
    rfl

end Crypto.BlsFp12Frobenius.X86_64
