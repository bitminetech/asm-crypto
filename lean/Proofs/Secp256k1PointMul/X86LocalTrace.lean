import Proofs.Secp256k1PointMul.X86SelectorTrace

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents)

attribute [local irreducible] execute

set_option maxRecDepth 18000
set_option maxHeartbeats 300000

private theorem before_selector {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (c : WithScalar a s) (i : Fin 256) (pc : s.rip = base + 318#64)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let bit := !(scalarValue s).testBit i.val
    Work base a (examined s) ∧ (examined s).rip = base + 336#64 ∧
    Work base a (masked s) ∧ (masked s).rip = base + 344#64 ∧ (masked s).regs.get .rcx = 0#64 ∧
    ((masked s).regs.get .rax = if bit then -1#64 else 0#64) ∧
    (masked s).regs.get .rsp = s.regs.get .rsp ∧ (masked s).regs.get .r12 = s.regs.get .r12 := by
  have read := c.read_word i
  have probe : Inspected s (examined s) i := inspect_effect s i w.live counter (read _ ⟨0, by change 0 < 8; decide, by simp⟩).1
    (read _ ⟨7, by change 7 < 8; decide, rfl⟩).1
  have m : Masked (examined s) (masked s) := mask_effect (examined s) probe.live
  have first := inspect_replay w pc i counter read
  have ePC : (examined s).rip = base + 336#64 := by rw [probe.pc, pc, BitVec.add_assoc]; rfl
  have eWork := w.after_replay first (probe.keeps _ (by decide) (by decide)) probe.live
  have second := mask_replay eWork ePC
  have mPC : (masked s).rip = base + 344#64 := by rw [m.pc, ePC, BitVec.add_assoc]; rfl
  have mWork := eWork.after_replay second (m.keeps _ (by decide) (by decide)) m.live
  have keeps (r : GPR) (h : r ≠ .rax) (k : r ≠ .rcx) := (m.keeps r h k).trans (probe.keeps r h k)
  refine ⟨eWork, ePC, mWork, mPC, m.cursor, ?_, keeps _ (by decide) (by decide), keeps _ (by decide) (by decide)⟩
  rw [m.mask, probe.value]
  rfl

private theorem inspect_public {base : Val} {a b : Authority} {s t : Cpu}
    (w : Work base a s) (v : Work base b t) (ws : WithScalar a s) (vs : WithScalar b t) (i : Fin 256)
    (pc : s.rip = t.rip) (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (indexT : t.regs.get .r12 = BitVec.ofNat 64 i.val) (scalar : s.regs.get .rbp = t.regs.get .rbp)
    (liveS : (examined s).ms = none) (liveT : (examined t).ms = none) :
    parentTrace inspect s = parentTrace inspect t := by
  have data : dataEvents inspect s = dataEvents inspect t := by
    rw [inspect_data s i w.live indexS, inspect_data t i v.live indexT]
    simp only [scalarLimb, scalar]
  exact fragment_public local_checked.1 pc liveS liveT
    (inspect_grants s i w.live indexS (ws.read_word i)) (inspect_grants t i v.live indexT (vs.read_word i)) data

private theorem mask_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute mask s).ms = none) (liveT : (execute mask t).ms = none) :
    parentTrace mask s = parentTrace mask t :=
  fragment_public_of_defined local_checked.2.1 pc liveS liveT
    (show dataEvents mask s = some [] from by rw [mask_exact]; rfl)
    (show dataEvents mask t = some [] from by rw [mask_exact]; rfl)

private theorem latch_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute latch s).ms = none) (liveT : (execute latch t).ms = none) :
    parentTrace latch s = parentTrace latch t :=
  fragment_public_of_defined local_checked.2.2.2 pc liveS liveT
    (show dataEvents latch s = some [] from by rw [latch_exact]; rfl)
    (show dataEvents latch t = some [] from by rw [latch_exact]; rfl)

private theorem chosen_pc_live {base : Val} {a : Authority} {s : Cpu} {bit : Bool}
    (w : Work base a (masked s)) (pc : (masked s).rip = base + 344#64)
    (cursor : (masked s).regs.get .rcx = 0#64)
    (maskValue : (masked s).regs.get .rax = if bit then -1#64 else 0#64) (i : Fin 256)
    (counter : (masked s).regs.get .r12 = BitVec.ofNat 64 i.val) :
    (chosen s).rip = base + 373#64 ∧ (selectRound s).ms = none := by
  have here : SelectPrefixView (masked s) (chosen s) 12 bit :=
    (select_prefix (masked s) bit w pc cursor maskValue 12 (by decide)).2
  have rip : (chosen s).rip = base + 373#64 :=
    (show (chosen s).rip = (masked s).rip + 29#64 from here.pc).trans
      ((congrArg (· + 29#64) pc).trans (BitVec.add_assoc _ _ _))
  have index := (here.frame .r12 (by decide) (by decide) (by decide)).trans counter
  have target : canonical ((chosen s).rip - 87#64) = true := by
    rw [rip, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact w.addr 286 (by decide)
  exact ⟨rip, (latch_effect (chosen s) i here.live index target).live⟩

theorem selection_trace_public {base : Val} {a b : Authority} {s t : Cpu}
    (w : Work base a s) (v : Work base b t) (ws : WithScalar a s) (vs : WithScalar b t) (i : Fin 256)
    (pcS : s.rip = base + 318#64) (pcT : t.rip = base + 318#64)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (indexT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (sameSP : s.regs.get .rsp = t.regs.get .rsp) (sameScalar : s.regs.get .rbp = t.regs.get .rbp) :
    selectRoundEvents s = selectRoundEvents t := by
  obtain ⟨es, epS, ms, mpS, zeroS, bitS, spS, ctS⟩ := before_selector w ws i pcS indexS
  obtain ⟨et, epT, mt, mpT, zeroT, bitT, spT, ctT⟩ := before_selector v vs i pcT indexT
  have first := inspect_public w v ws vs i (pcS.trans pcT.symm) indexS indexT sameScalar es.live et.live
  have second := mask_public (epS.trans epT.symm) ms.live mt.live
  have third := select_trace_public ms mt mpS mpT (spS.trans (sameSP.trans spT.symm)) zeroS zeroT bitS bitT 12 (by decide)
  obtain ⟨endS, liveS⟩ := chosen_pc_live ms mpS zeroS bitS i (ctS.trans indexS)
  obtain ⟨endT, liveT⟩ := chosen_pc_live mt mpT zeroT bitT i (ctT.trans indexT)
  have fourth := latch_public (endS.trans endT.symm) liveS liveT
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append first second) third) fourth

end Crypto.Secp256k1.PointMul.X86_64
