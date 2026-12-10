import Proofs.BlsFpPow.ARMStandardSquare

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

attribute [local irreducible] powerValue readWords

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem four_squares {base : Word} (c : Invocation base) {s : State}
    (work : WorkingMemory c s) (live : s.status = .Running)
    (pc : s.pc = base + 280#64)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (a : Fp) (n : Nat)
    (value : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n) :
    ∃ out events,
      LinkedExecution (imageAt base) s events out ∧
      (readWords out.mem (slot c.cpu 0).base).value = powerValue a (n * 16) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords out.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      out.pc = s.pc + 64#64 ∧ out.sp = s.sp ∧ out.status = .Running ∧ WorkingMemory c out ∧
      (imageAt base .wrapper).CodeLoaded out.mem ∧ (imageAt base .product).CodeLoaded out.mem ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 := by
  obtain ⟨s1, e1, p1, v1, f1, pc1, sp1, l1, w1, k1, m1, r19₁, r20₁, r21₁, r22₁, r23₁⟩ :=
    square_step_value c .first work live (by simpa only [SquareSite.offset, SquareSite.call, MulSite.offset] using pc)
      wrapper product a n (by simpa only [SquareSite.source] using value)
  have at1 : s1.pc = base + BitVec.ofNat 64 SquareSite.second.offset := by
    rw [pc1, pc]
    change base + 280#64 + 16#64 = base + 296#64
    bv_omega
  obtain ⟨s2, e2, p2, v2, f2, pc2, sp2, l2, w2, k2, m2, r19₂, r20₂, r21₂, r22₂, r23₂⟩ :=
    square_step_value c .second w1 l1 at1 k1 m1 a (n+n) (by simpa only [SquareSite.source, SquareSite.destination] using v1)
  have at2 : s2.pc = base + BitVec.ofNat 64 SquareSite.third.offset := by
    rw [pc2, pc1, pc]
    change base + 280#64 + 16#64 + 16#64 = base + 312#64
    bv_omega
  obtain ⟨s3, e3, p3, v3, f3, pc3, sp3, l3, w3, k3, m3, r19₃, r20₃, r21₃, r22₃, r23₃⟩ :=
    square_step_value c .third w2 l2 at2 k2 m2 a ((n+n)+(n+n)) (by simpa only [SquareSite.source, SquareSite.destination] using v2)
  have at3 : s3.pc = base + BitVec.ofNat 64 SquareSite.fourth.offset := by
    rw [pc3, pc2, pc1, pc]
    change base + 280#64 + 16#64 + 16#64 + 16#64 = base + 328#64
    bv_omega
  obtain ⟨s4, e4, p4, v4, f4, pc4, sp4, l4, w4, k4, m4, r19₄, r20₄, r21₄, r22₄, r23₄⟩ :=
    square_step_value c .fourth w3 l3 at3 k3 m3 a (((n+n)+(n+n))+((n+n)+(n+n)))
      (by simpa only [SquareSite.source, SquareSite.destination] using v3)
  refine ⟨s4, e1 ++ e2 ++ e3 ++ e4, ?_, ?_, ?_, ?_, ?_, l4, w4, k4, m4,
    r19₄.trans (r19₃.trans (r19₂.trans r19₁)), r20₄.trans (r20₃.trans (r20₂.trans r20₁)),
    r21₄.trans (r21₃.trans (r21₂.trans r21₁)), r22₄.trans (r22₃.trans (r22₂.trans r22₁)),
    r23₄.trans (r23₃.trans (r23₂.trans r23₁))⟩
  · simpa only [List.append_assoc] using ((p1.append p2).append p3).append p4
  · have arithmetic : (((n+n)+(n+n))+((n+n)+(n+n))) + (((n+n)+(n+n))+((n+n)+(n+n))) = n * 16 := by omega
    simpa only [SquareSite.destination, arithmetic] using v4
  · intro j bound
    have d0 : (slot c.cpu 0).Disjoint (slot c.cpu j) := slot_separated c (by change 0 < j.val; omega)
    have d1 : (slot c.cpu 1).Disjoint (slot c.cpu j) := slot_separated c (by change 1 < j.val; omega)
    exact (f4 j d0).trans ((f3 j d1).trans ((f2 j d0).trans (f1 j d1)))
  · rw [pc4, pc3, pc2, pc1]; bv_omega
  · exact sp4.trans (sp3.trans (sp2.trans sp1))

end Crypto.BlsFpPow.ARM64.Standard
