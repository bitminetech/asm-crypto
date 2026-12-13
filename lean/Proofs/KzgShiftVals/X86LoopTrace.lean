import Proofs.KzgShiftVals.X86BookendsTrace

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Kzg.FrMul.X86_64 (observe)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Bls (Fr)

def stepLength : Nat := 25 + 2 * Crypto.Kzg.FrMul.X86_64.program.length

private theorem observe_length (ops : List Instr) (s : Cpu) : (observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i ops ih => simp only [observe, List.length_cons, ih]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem iteration_length (s : Cpu) : (iterationTrace s).length = stepLength := by
  have scalar : (wrapperEvents testIndex s).length = 2 := wrapperEvents_length _ _
  have value : (Site.value.childEvents (tested s)).length = 6 + Crypto.Kzg.FrMul.X86_64.program.length := by
    simp only [Site.childEvents, Site.callEvents, Site.argEvents, valueEvents, List.length_append,
      wrapperEvents_length, List.length_singleton, observe_length]
    rfl
  have power : (Site.power.childEvents (afterValue s)).length = 4 + Crypto.Kzg.FrMul.X86_64.program.length := by
    simp only [Site.childEvents, Site.callEvents, Site.argEvents, List.length_append, wrapperEvents_length,
      List.length_singleton, observe_length]
    rfl
  have copyV : (Site.value.copyEvents (Site.value.childResult (tested s))).length = 7 := rfl
  have copyP : (Site.power.copyEvents (Site.power.childResult (afterValue s))).length = 4 := rfl
  have tail : (wrapperEvents nextIndex (afterPower s)).length = 2 := wrapperEvents_length _ _
  unfold iterationTrace valueTrace Site.events
  simp only [List.length_append, scalar, value, power, copyV, copyP, tail, stepLength]
  omega

private theorem multiply_target {base : Val} (c : Invocation base) : canonical (multiplyBase base) = true := by
  have h := (c.multiplyCode.code 0 (by decide +kernel)).1
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

theorem iteration_public {base : Val} {c d : Invocation base} {s t : Cpu} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) (fit : i < c.n) :
    iterationTrace s = iterationTrace t := by
  have fitT : i < d.n := same.n ▸ fit
  obtain ⟨pcS, regsS, _, liveS⟩ := branch_fields left
  obtain ⟨pcT, regsT, _, liveT⟩ := branch_fields right
  have addrS : (tested s).rip = base + BitVec.ofNat 64 Site.value.start := by rw [pcS, if_pos fit]; rfl
  have addrT : (tested t).rip = base + BitVec.ofNat 64 Site.value.start := by rw [pcT, if_pos fitT]; rfl
  have stack : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by
    rw [regsS, regsT]
    exact same_stack same left right
  obtain ⟨firstS, valS, destS⟩ := update_value left fit
  obtain ⟨firstT, valT, destT⟩ := update_value right fitT
  have dest : Site.value.dest (tested s) = Site.value.dest (tested t) := by
    rw [destS, destT]
    change c.cpu.regs.get .rdi + BitVec.ofNat 64 (32 * i) = d.cpu.regs.get .rdi + BitVec.ofNat 64 (32 * i)
    rw [same.values]
  have callOne := multiply_public Site.value addrS addrT liveS liveT (multiply_target c) stack dest stack
    valS valT
  obtain ⟨_, powS, _⟩ := update_power left fit firstS valS destS
  obtain ⟨_, powT, _⟩ := update_power right fitT firstT valT destT
  have stack' : (afterValue s).regs.get .rsp = (afterValue t).regs.get .rsp :=
    valS.stack.trans (stack.trans valT.stack.symm)
  have factor : Site.power.right (afterValue s) = Site.power.right (afterValue t) := by
    change (afterValue s).regs.get .r12 = (afterValue t).regs.get .r12
    rw [valS.keep .r12 (by decide), valT.keep .r12 (by decide), regsS, regsT, left.factor, right.factor]
    exact same.factor
  have callTwo := multiply_public Site.power valS.pc valT.pc valS.live valT.live (multiply_target c) stack' stack'
    factor powS powT
  have branch := test_public (left.pc.trans right.pc.symm) left.live right.live
  have latch := latch_public (powS.pc.trans powT.pc.symm) powS.live powT.live
  simp only [iterationTrace, valueTrace, branch, callOne, callTwo, latch]

theorem loop_paired {base : Val} {c d : Invocation base} {s t : Cpu} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) :
    ∃ u v trace, trace.length = stepLength * (c.n - i) ∧
      LinkedReplay base c.authority s trace u ∧ LinkedReplay base d.authority t trace v ∧
      LoopAt c u c.n ∧ LoopAt d v d.n := by
  have range := left.range
  have bound : i + (c.n - i) = c.n := by omega
  generalize e : c.n - i = remaining at bound
  clear e range
  induction remaining generalizing s t i with
  | zero =>
    have last : i = c.n := by omega
    have endRight : i = d.n := last.trans same.n
    exact ⟨s, t, [], by simp, .nil _, .nil _, last ▸ left, endRight ▸ right⟩
  | succ n ih =>
    have fits : i < c.n := by omega
    have fitsRight : i < d.n := same.n ▸ fits
    obtain ⟨frontS, middleS⟩ := next_iteration left fits
    obtain ⟨frontT, middleT⟩ := next_iteration right fitsRight
    obtain ⟨u, v, rest, count, lastS, lastT, endS, endT⟩ := ih middleS middleT (by omega)
    have sameOne := iteration_public same left right fits
    refine ⟨u, v, iterationTrace s ++ rest, ?_, frontS.append lastS,
      sameOne.symm ▸ frontT.append lastT, endS, endT⟩
    rw [List.length_append, iteration_length, count]
    simp [Nat.mul_succ, Nat.add_comm]

end Crypto.Kzg.ShiftVals.X86_64
