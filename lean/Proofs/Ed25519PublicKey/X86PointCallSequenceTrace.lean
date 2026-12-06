import Proofs.Ed25519PublicKey.X86PointFieldTrace
import Proofs.Ed25519PublicKey.X86PointDataFlow

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

private theorem argsLive {op i base authority s} (place : PointCallAccess op i base authority s) : s.ms = none := by
  have ready := place.args
  unfold pointArgs at ready
  cases ready with
  | next first _ => exact first.live

private theorem pointCall_startPC {op i base authS authT s t}
    (a : PointCallAccess op i base authS s) (b : PointCallAccess op i base authT t) : s.rip = t.rip := by
  let opCall := callAt op i
  have ps := pointArgs_pc opCall s (argsLive a)
  have pt := pointArgs_pc opCall t (argsLive b)
  have same : (run (pointArgs opCall) s).rip = (run (pointArgs opCall) t).rip := a.branch.site.trans b.branch.site.symm
  rw [ps, pt] at same
  simpa only [BitVec.add_left_inj] using same

set_option maxRecDepth 8192 in
theorem pointFieldSequence_linkedTracePublic_count {windows base authS authT s t} (op : PointOperation)
    (a : PointCorePlacement op (imageBase windows base (pointRoutine op)) authS s)
    (b : PointCorePlacement op (imageBase windows base (pointRoutine op)) authT t)
    (readS : PointDataPlacement op s) (readT : PointDataPlacement op t)
    (sp : (pointOperands op s).regs.get .rsp = (pointOperands op t).regs.get .rsp)
    (buf : (pointOperands op s).regs.get .rbx = (pointOperands op t).regs.get .rbx)
    (n : Nat) (bound : n ≤ (pointCallList op).length) :
    ∃ events, LinkedReplay windows base authS (pointOperands op s) events (pointFieldPrefix op s n) ∧
      LinkedReplay windows base authT (pointOperands op t) events (pointFieldPrefix op t n) ∧ events.length ≤ n * 4096 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    have fits : n < (pointCallList op).length := by omega
    let i : Fin (pointCallList op).length := ⟨n, fits⟩
    obtain ⟨_, frontS, frontT, firstCount⟩ := ih (by omega)
    have first := a.calls i
    have second := b.calls i
    have viewS := prefix_keeps a readS n (by omega)
    have viewT := prefix_keeps b readT n (by omega)
    have stack := viewS.1.trans (sp.trans viewT.1.symm)
    have rb := viewS.2.trans (buf.trans viewT.2.symm)
    obtain ⟨_, callS, callT, lastCount⟩ := pointCall_linkedTracePublic_count op i first second (pointCall_startPC first second) stack rb
    rw [pointFieldPrefix, dif_pos fits, pointFieldPrefix, dif_pos fits]
    exact ⟨_, frontS.append callS, frontT.append callT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem pointFieldSequence_linkedTracePublic {windows base authS authT s t} (op : PointOperation)
    (a : PointCorePlacement op (imageBase windows base (pointRoutine op)) authS s)
    (b : PointCorePlacement op (imageBase windows base (pointRoutine op)) authT t)
    (readS : PointDataPlacement op s) (readT : PointDataPlacement op t)
    (sp : (pointOperands op s).regs.get .rsp = (pointOperands op t).regs.get .rsp)
    (buf : (pointOperands op s).regs.get .rbx = (pointOperands op t).regs.get .rbx)
    (n : Nat) (bound : n ≤ (pointCallList op).length) :
    ∃ events, LinkedReplay windows base authS (pointOperands op s) events (pointFieldPrefix op s n) ∧
      LinkedReplay windows base authT (pointOperands op t) events (pointFieldPrefix op t n) := by
  obtain ⟨events, ps, pt, _⟩ := pointFieldSequence_linkedTracePublic_count op a b readS readT sp buf n bound
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.X86_64
