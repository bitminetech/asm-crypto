import Proofs.Ed25519PublicKey.X86PowerFieldTrace
import Proofs.Ed25519PublicKey.X86PowerReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Invert (exponent)
open Crypto.X25519.Invert.X86_64 (decrement decrement_effect)

private def powerBranch : Instr := ⟨.jcc .ge (-66#64), 2⟩

private theorem powerLatch_observed {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode powerLatchCode s = observeScalarCode powerLatchCode t := by
  change [(s.rip, decrement, []), ((step decrement s).rip, powerBranch, [])] =
    [(t.rip, decrement, []), ((step decrement t).rip, powerBranch, [])]
  rw [show (step decrement s).rip = _ from congrArg Cpu.rip (decrement_effect s ls),
    show (step decrement t).rip = _ from congrArg Cpu.rip (decrement_effect t lt), pc]

set_option maxRecDepth 8192 in
theorem powerLatch_control (s : Cpu) (i : Fin 255)
    (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (canonicalPC : canonical (s.rip - 60#64) = true) :
    let out := run powerLatchCode s
    out.rip = (if 0 < i.val then s.rip - 60#64 else s.rip + 6#64) ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  let next := step decrement s
  have effect := decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have branchPC : next.rip + 2#64 + (-66#64) = s.rip - 60#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have branch : Cc.ge.eval next.flags = decide (0 < i.val) := by
    change Cc.ge.eval (step decrement s).flags = _
    rw [effect, index]
    have checked : ∀ j : Fin 255, Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
        decide (0 < j.val) := by decide +kernel
    exact checked i
  have stack : next.regs.get .rsp = s.regs.get .rsp := by
    change (step decrement s).regs.get .rsp = _
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rsp)]
  change (step powerBranch next).rip = _ ∧ (step powerBranch next).regs.get .rsp = _ ∧ (step powerBranch next).ms = _
  rw [powerBranch, step_jcc _ _ nextLive (fun _ => branchPC.symm ▸ canonicalPC)]
  refine ⟨?_, stack, nextLive⟩
  change (if Cc.ge.eval next.flags then next.rip + 2#64 + (-66#64) else next.rip + 2#64) = _
  rw [branch, branchPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

private theorem powerLatch_matched {windows base a b s t}
    (ps : PowerAccess (imageBase windows base .fieldPower) a s powerLatchCode)
    (pt : PowerAccess (imageBase windows base .fieldPower) b t powerLatchCode)
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    ∃ es, LinkedReplay windows base a s es (run powerLatchCode s) ∧
      LinkedReplay windows base b t es (run powerLatchCode t) ∧ es.length = powerLatchCode.length :=
  ⟨_, LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) (scalarAccessTrace ps),
    (powerLatch_observed pc ls lt).symm ▸ LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) (scalarAccessTrace pt), (scalarAccessTrace ps).event_count⟩

private theorem powerProbeMatched {windows base a b s t} (index : Fin 255)
    (ps : PowerRoundPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerRoundPlacement (imageBase windows base .fieldPower) b t)
    (ms : ExponentProbeBindings (imageBase windows base .fieldPower) s index)
    (mt : ExponentProbeBindings (imageBase windows base .fieldPower) t index)
    (table : (powerSquared s).regs.get .r13 = (powerSquared t).regs.get .r13) :
    ∃ es, LinkedReplay windows base a (powerSquared s) es (powerProbed s) ∧
      LinkedReplay windows base b (powerSquared t) es (powerProbed t) ∧ es.length ≤ 32 := by
  have one := (powerProbe_replaysPublic index ps ms.pc ms.live ms.index ms.table ms.target).1
  have two := (powerProbe_replaysPublic index pt mt.pc mt.live mt.index mt.table mt.target).1
  have matching : powerLoadEvents (powerSquared s).rip (powerLimbAddress (powerSquared s) index.val) ++
      powerTailEvents ((powerSquared s).rip + 15#64) =
    powerLoadEvents (powerSquared t).rip (powerLimbAddress (powerSquared t) index.val) ++
      powerTailEvents ((powerSquared t).rip + 15#64) := by
    rw [ms.pc, mt.pc, powerLimbAddress, powerLimbAddress, table]
  exact ⟨_, one, matching.symm ▸ two, by change 7 ≤ 32; decide⟩

set_option maxRecDepth 8192 in
private theorem powerSelectMatched {windows base a b s t} (index : Fin 255)
    (ps : PowerRoundPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerRoundPlacement (imageBase windows base .fieldPower) b t)
    (ms : ExponentProbeBindings (imageBase windows base .fieldPower) s index)
    (mt : ExponentProbeBindings (imageBase windows base .fieldPower) t index)
    (sp : (powerProbed s).regs.get .rsp = (powerProbed t).regs.get .rsp) :
    ∃ es, LinkedReplay windows base a (powerProbed s) es (powerBeforeLatch (imageBase windows base .fieldPower) s) ∧
      LinkedReplay windows base b (powerProbed t) es (powerBeforeLatch (imageBase windows base .fieldPower) t) ∧
      (powerBeforeLatch (imageBase windows base .fieldPower) s).rip =
        (powerBeforeLatch (imageBase windows base .fieldPower) t).rip ∧ es.length ≤ 4096 := by
  let power := imageBase windows base .fieldPower
  have cs := powerRound_probeEffect power s index ms.pc ms.live ms.index ms.table ms.target
  have ct := powerRound_probeEffect power t index mt.pc mt.live mt.index mt.table mt.target
  have probedPC := cs.1.trans ct.1.symm
  have bs := powerRound_takesProduct power s index ms.pc ms.live ms.index ms.table ms.target
  have bt := powerRound_takesProduct power t index mt.pc mt.live mt.index mt.table mt.target
  by_cases bit : exponent.testBit index.val = true
  · have ss := bs.mpr bit
    have st := bt.mpr bit
    have callS := ps.productCall ss
    have callT := pt.productCall st
    have es := (powerRound_replays ps).productCall ss
    have et := (powerRound_replays pt).productCall st
    obtain ⟨_, pickedS, pickedT, endPC, _, _, count⟩ :=
      powerFieldCall_linkedTracePublic_count false powerProductDisplacement (ps.productArgs ss) (pt.productArgs st)
        es et callS.canonical callT.canonical callS.live callT.live (ps.product ss) (pt.product st)
        cs.2 ct.2 probedPC sp
    rw [powerBeforeLatch, if_pos ss, powerBeforeLatch, if_pos st]
    exact ⟨_, pickedS, pickedT, endPC, count⟩
  · rw [powerBeforeLatch, if_neg (fun h => bit (bs.mp h)), powerBeforeLatch, if_neg (fun h => bit (bt.mp h))]
    exact ⟨[], .nil _, .nil _, probedPC, by decide⟩

set_option maxRecDepth 8192 in
theorem powerRound_linkedTracePublic_count {windows base a b s t} (index : Fin 255)
    (ps : PowerRoundPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerRoundPlacement (imageBase windows base .fieldPower) b t)
    (ms : ExponentProbeBindings (imageBase windows base .fieldPower) s index)
    (mt : ExponentProbeBindings (imageBase windows base .fieldPower) t index)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none)
    (table : (powerSquared s).regs.get .r13 = (powerSquared t).regs.get .r13)
    (probedSP : (powerProbed s).regs.get .rsp = (powerProbed t).regs.get .rsp)
    (latchS : (powerBeforeLatch (imageBase windows base .fieldPower) s).ms = none)
    (latchT : (powerBeforeLatch (imageBase windows base .fieldPower) t).ms = none) :
    ∃ es, LinkedReplay windows base a s es (powerRound (imageBase windows base .fieldPower) s) ∧
      LinkedReplay windows base b t es (powerRound (imageBase windows base .fieldPower) t) ∧ es.length ≤ 8256 := by
  obtain ⟨_, squareS, squareT, _, _, _, squareCount⟩ :=
    powerFieldCall_linkedTracePublic_count true powerSquareDisplacement ps.squareArgs pt.squareArgs
      (powerRound_replays ps).squareCall (powerRound_replays pt).squareCall
      ps.squareCall.canonical pt.squareCall.canonical ps.squareCall.live pt.squareCall.live
      ps.square pt.square ls lt pc sp
  obtain ⟨_, probeS, probeT, probeCount⟩ := powerProbeMatched index ps pt ms mt table
  obtain ⟨_, selectS, selectT, latchPC, selectCount⟩ := powerSelectMatched index ps pt ms mt probedSP
  obtain ⟨_, doneS, doneT, latchCount⟩ := powerLatch_matched ps.latch pt.latch latchPC latchS latchT
  refine ⟨_, ((squareS.append probeS).append selectS).append doneS,
    ((squareT.append probeT).append selectT).append doneT, ?_⟩
  have latchBound : powerLatchCode.length ≤ 32 := by decide +kernel
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem powerRound_linkedTracePublic {windows base a b s t} (index : Fin 255)
    (ps : PowerRoundPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerRoundPlacement (imageBase windows base .fieldPower) b t)
    (ms : ExponentProbeBindings (imageBase windows base .fieldPower) s index)
    (mt : ExponentProbeBindings (imageBase windows base .fieldPower) t index)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none)
    (table : (powerSquared s).regs.get .r13 = (powerSquared t).regs.get .r13)
    (probedSP : (powerProbed s).regs.get .rsp = (powerProbed t).regs.get .rsp)
    (latchS : (powerBeforeLatch (imageBase windows base .fieldPower) s).ms = none)
    (latchT : (powerBeforeLatch (imageBase windows base .fieldPower) t).ms = none) :
    ∃ es, LinkedReplay windows base a s es (powerRound (imageBase windows base .fieldPower) s) ∧
      LinkedReplay windows base b t es (powerRound (imageBase windows base .fieldPower) t) := by
  obtain ⟨es, a', b', _⟩ := powerRound_linkedTracePublic_count index ps pt ms mt pc sp ls lt table probedSP latchS latchT
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.X86_64
