import Proofs.BlsG1Add.ARMSelectorEntry
import Proofs.BlsG1Add.ARMSelectorScan

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

abbrev eqS := equalityCheck 192#12 240#12 .x4
abbrev eqU := equalityCheck 96#12 144#12 .x5
abbrev infQ := infinityCheck .x1 .x6
abbrev infP := infinityCheck .x0 .x7

def readInfluence (s : State) (p : Word) := (readWords s.mem p).value

structure PredicateRights (s : State) : Prop where
  s₁ : Reads s.mem (s.readReg64 .x3+192#64)
  s₂ : Reads s.mem (s.readReg64 .x3+240#64)
  u₁ : Reads s.mem (s.readReg64 .x3+96#64)
  u₂ : Reads s.mem (s.readReg64 .x3+144#64)
  z₁ : Reads s.mem (s.readReg64 .x0+96#64)
  z₂ : Reads s.mem (s.readReg64 .x1+96#64)

def predicates (s : State) : State := runDecoded predicateCode s

structure PredicateFacts (s t : State) : Prop where
  effect : ScanEffect s t 288#64
  sameS : t.readReg64 .x4 = boolWord (readInfluence s (s.readReg64 .x3+192#64) ==
    readInfluence s (s.readReg64 .x3+240#64))
  sameU : t.readReg64 .x5 = boolWord (readInfluence s (s.readReg64 .x3+96#64) ==
    readInfluence s (s.readReg64 .x3+144#64))
  secondInfinity : t.readReg64 .x6 = boolWord (readInfluence s (s.readReg64 .x1+96#64) == 0)
  firstInfinity : t.readReg64 .x7 = boolWord (readInfluence s (s.readReg64 .x0+96#64) == 0)
  keep : RegisterFrame (fun i => i ≤ 3 || 18 ≤ i) s t

private theorem predicate_frame (s : State) :
    RegisterFrame (fun i => i ≤ 3 || 18 ≤ i) s (predicates s) :=
  Crypto.AES128CTR.ARM64.decoded_register_frame _ _ _ (by decide +kernel)

theorem predicate_facts (s : State) (read : PredicateRights s) : PredicateFacts s (predicates s) := by
  let a := runDecoded eqS s
  let b := runDecoded eqU a
  let c := runDecoded infQ b
  let d := runDecoded infP c
  have effectA : ScanEffect s a 92#64 := equality_scan_effect s 192#12 240#12 4#5 (by decide) read.s₁ read.s₂
  have fa := equal_s_frame s
  have a0 : a.readReg64 .x0 = s.readReg64 .x0 := fa.regs 0#5 (by decide)
  have a1 : a.readReg64 .x1 = s.readReg64 .x1 := fa.regs 1#5 (by decide)
  have a3 : a.readReg64 .x3 = s.readReg64 .x3 := fa.regs 3#5 (by decide)
  have u₁ : Reads a.mem (a.readReg64 .x3+96#64) := by
    rw [effectA.mem, a3]
    exact read.u₁
  have u₂ : Reads a.mem (a.readReg64 .x3+144#64) := by
    rw [effectA.mem, a3]
    exact read.u₂
  have effectB : ScanEffect a b 92#64 := equality_scan_effect a 96#12 144#12 5#5 (by decide) u₁ u₂
  have fb := equal_u_frame a
  have b0 : b.readReg64 .x0 = a.readReg64 .x0 := fb.regs 0#5 (by decide)
  have b1 : b.readReg64 .x1 = a.readReg64 .x1 := fb.regs 1#5 (by decide)
  have b4 : b.readReg64 .x4 = a.readReg64 .x4 := fb.regs 4#5 (by decide)
  have z₂ : Reads b.mem (b.readReg64 .x1+96#64) := by
    rw [effectB.mem, effectA.mem, b1, a1]
    exact read.z₂
  have effectC : ScanEffect b c 52#64 := infinity_scan_effect b true 6#5 (by decide) z₂
  have fc := second_infinity_frame b
  have c0 : c.readReg64 .x0 = b.readReg64 .x0 := fc.regs 0#5 (by decide)
  have c4 : c.readReg64 .x4 = b.readReg64 .x4 := fc.regs 4#5 (by decide)
  have c5 : c.readReg64 .x5 = b.readReg64 .x5 := fc.regs 5#5 (by decide)
  have z₁ : Reads c.mem (c.readReg64 .x0+96#64) := by
    rw [effectC.mem, effectB.mem, effectA.mem, c0, b0, a0]
    exact read.z₁
  have effectD : ScanEffect c d 52#64 := infinity_scan_effect c false 7#5 (by decide) z₁
  have fd := first_infinity_frame c
  have d4 : d.readReg64 .x4 = c.readReg64 .x4 := fd.regs 4#5 (by decide)
  have d5 : d.readReg64 .x5 = c.readReg64 .x5 := fd.regs 5#5 (by decide)
  have d6 : d.readReg64 .x6 = c.readReg64 .x6 := fd.regs 6#5 (by decide)
  have endpoint : predicates s = d := by
    unfold predicates predicateCode
    simp only [run_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, predicate_frame s⟩
  · rw [endpoint]
    refine ⟨effectD.mem.trans (effectC.mem.trans (effectB.mem.trans effectA.mem)),
      effectD.sp.trans (effectC.sp.trans (effectB.sp.trans effectA.sp)), ?_,
      effectD.live.trans (effectC.live.trans (effectB.live.trans effectA.live))⟩
    rw [effectD.pc, effectC.pc, effectB.pc, effectA.pc, BitVec.add_assoc,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [endpoint, d4, c4, b4]
    exact equality_result s 192#12 240#12 4#5 (by decide) read.s₁ read.s₂
  · rw [endpoint, d5, c5]
    unfold readInfluence
    rw [← effectA.mem, ← a3]
    exact equality_result a 96#12 144#12 5#5 (by decide) u₁ u₂
  · rw [endpoint, d6]
    unfold readInfluence
    rw [← effectA.mem, ← effectB.mem, ← a1, ← b1]
    exact infinity_result b true 6#5 (by decide) z₂
  · rw [endpoint]
    unfold readInfluence
    rw [← effectA.mem, ← effectB.mem, ← effectC.mem, ← a0,
      ← b0, ← c0]
    exact infinity_result c false 7#5 (by decide) z₁

theorem predicate_image : checkStraightLine selectProgram 8 predicateCode = true := by decide +kernel

theorem run_predicates {base : Word} {s : State} (read : PredicateRights s)
    (loaded : (Image.selector.program base).CodeLoaded s.mem)
    (atStart : s.pc = selectorBase base + 8#64) (live : s.status = .Running) :
    ∃ obs, FamilyPath base s obs (predicates s) ∧ PredicateFacts s (predicates s) := by
  have f := predicate_facts s read
  have pc : s.pc = selectorBase base + BitVec.ofNat 64 8 := atStart
  obtain ⟨obs, walk⟩ := fragment_replay predicate_image pc loaded (f.effect.live.trans live)
  exact ⟨obs, to_family_path (replay_linked (routine := .selector) walk
    (checkStraightLine_permitted predicate_image)), f⟩

end Crypto.BlsG1Add.ARM64
