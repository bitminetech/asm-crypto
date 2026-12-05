import Proofs.KzgFrPow.ARMPowerBody
import Proofs.KzgFrPow.ARMPublicScan
import Proofs.KzgFrInverse.ARMPublicFinish

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrInverse.ARM64

def coreBound : Nat := 6 * 256 + 1 + 450 * 256

theorem core_paired {base : Word} {e : ExponentWords} {s t : State}
    (left : RoundResources base s e) (right : RoundResources base t e)
    (leftReady : ScanReady base e s 255) (rightReady : ScanReady base e t 255)
    (stack : s.sp = t.sp) (table : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ trace, trace.length ≤ coreBound ∧
      LinkedExecution (imageAt base) s trace (powerCore e s) ∧
      LinkedExecution (imageAt base) t trace (powerCore e t) := by
  obtain ⟨first, firstCount, firstLeft, firstRight⟩ := scan_paired 255 (by decide) leftReady rightReady stack table
  let u := scanFor e 256 s
  let v := scanFor e 256 t
  let n := rounds e.value 256
  have lScan : SearchResult base e s u 256 := scan_for e s 255 (by decide) leftReady.pc leftReady.loaded
    leftReady.inputs leftReady.live leftReady.counter
  have rScan : SearchResult base e t v 256 := scan_for e t 255 (by decide) rightReady.pc rightReady.loaded
    rightReady.inputs rightReady.live rightReady.counter
  by_cases zero : n = 0
  · have done (a : State) : powerCore e a = scanFor e 256 a := by
      unfold powerCore
      exact if_pos zero
    rw [done, done]
    exact ⟨first, firstCount.trans (by decide), firstLeft, firstRight⟩
  · have bound : n ≤ 256 := rounds_le e.value 256
    have remain : n - 1 + 1 = n := by omega
    have goS : u.pc = powerBase base + 0x7c#64 := by
      have seen : u.pc = powerBase base + (if n = 0 then 0xb4#64 else 0x7c#64) := lScan.location
      rwa [if_neg zero] at seen
    have goT : v.pc = powerBase base + 0x7c#64 := by
      have seen : v.pc = powerBase base + (if n = 0 then 0xb4#64 else 0x7c#64) := rScan.location
      rwa [if_neg zero] at seen
    have positive : 0 < n := Nat.pos_of_ne_zero zero
    obtain ⟨tail, tailCount, a, b⟩ := loop_paired_for u v (n - 1) (by omega)
      (left.after_control lScan.frame) (right.after_control rScan.frame) goS goT
      (lScan.frame.stack.trans (stack.trans rScan.frame.stack.symm))
      (lScan.frame.exponent.trans (table.trans rScan.frame.exponent.symm))
      (lScan.counter positive) (rScan.counter positive)
    have done (a : State) : powerCore e a = runRoundsFor e (n - 1) (scanFor e 256 a) := by
      unfold powerCore
      exact if_neg zero
    rw [done, done]
    refine ⟨first ++ tail, ?_, firstLeft.append a, firstRight.append b⟩
    have tailBound : tail.length ≤ 450 * 256 := by rw [remain] at tailCount; omega
    unfold coreBound
    rw [List.length_append]
    exact Nat.add_le_add firstCount tailBound

theorem body_paired {base : Word} {e : ExponentWords} {s t : State} (a : PowerInputs base s e)
    (b : PowerInputs base t e) (stack : s.sp = t.sp) (input : s.readReg64 .x1 = t.readReg64 .x1)
    (exponent : s.readReg64 .x2 = t.readReg64 .x2) :
    ∃ trace, trace.length ≤ 24 + coreBound ∧
      LinkedExecution (imageAt base) s trace (powerBody e s) ∧
      LinkedExecution (imageAt base) t trace (powerBody e t) := by
  have l := at_scan a.initialization a.pc a.live a.power a.iteration_grants a.copied
  have r := at_scan b.initialization b.pc b.live b.power b.iteration_grants b.copied
  have readyS : ScanReady base e (initialized s) 255 := ⟨l.site, l.resources.powerCode, l.resources.exponent, l.resources.live, l.counter⟩
  have readyT : ScanReady base e (initialized t) 255 := ⟨r.site, r.resources.powerCode, r.resources.exponent, r.resources.live, r.counter⟩
  have stackEq : (initialized s).sp = (initialized t).sp :=
    l.stack.trans ((congrArg (· - 160#64) stack).trans r.stack.symm)
  have tableS := (initialization_result s a.initialization).2.2.2.2.2.1
  have tableT := (initialization_result t b.initialization).2.2.2.2.2.1
  have tableEq : (initialized s).readReg64 .x20 = (initialized t).readReg64 .x20 :=
    tableS.trans (exponent.trans tableT.symm)
  obtain ⟨first, length, xs, xt⟩ := init_paired a.initialization b.initialization a.pc b.pc a.power b.power a.live b.live stack input
  obtain ⟨tail, count, ys, yt⟩ := core_paired l.resources r.resources readyS readyT stackEq tableEq
  refine ⟨first ++ tail, ?_, xs.append ys, xt.append yt⟩
  rw [List.length_append, length]
  exact Nat.add_le_add_left count _

def stepBound : Nat := 24 + coreBound + 14

theorem power_paired {base : Word} {e : ExponentWords} {s t : State} (a : PowerInputs base s e)
    (b : PowerInputs base t e) (fits : e.value < 2 ^ 256)
    (stack : s.sp = t.sp) (dest : s.readReg64 .x0 = t.readReg64 .x0)
    (input : s.readReg64 .x1 = t.readReg64 .x1) (exponent : s.readReg64 .x2 = t.readReg64 .x2)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ trace, trace.length ≤ stepBound ∧ LinkedExecution (imageAt base) s trace (powerSerial e s) ∧
      LinkedExecution (imageAt base) t trace (powerSerial e t) := by
  obtain ⟨p, pBound, beforeS, beforeT⟩ := body_paired a b stack input exponent
  obtain ⟨q, qBound, finishS, finishT⟩ := a.paired_finish b (body_result a fits) (body_result b fits) stack dest link
  refine ⟨p ++ q, ?_, beforeS.append finishS, beforeT.append finishT⟩
  rw [List.length_append, qBound, stepBound]
  exact Nat.add_le_add_right pBound _

end Crypto.Kzg.FrPow.ARM64
