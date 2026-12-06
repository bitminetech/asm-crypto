import Proofs.Ed25519FePow.X86Branch
import Proofs.Ed25519FePow.X86Code
import Proofs.Ed25519PublicKey.X86CallerPowerProbe

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Invert.X86_64 (shift_data)
open Crypto.Ed25519.PublicKey.X86_64 (FieldReadBytes PointControlAccess PointLocalPath pointDecode
  observedDataGrants fragmentDataGrants_fromObservations fragmentPlacement_fromText fragment_keepsText powerSquared powerProbeLoaded powerProbeShifted powerProbed powerLimbAddress
  powerProbeLoad blockObservation_eq_scalar powerLoad_observed powerLoadEvents powerShift powerProbeTest powerProbeLoad_effect)

def powerImage : List (Array UInt8) := Crypto.Ed25519.FePow.X86_64.instructions

abbrev PowerAccess := MachineSeedAccess pointDecode powerImage
abbrev PowerPath := PointLocalPath powerImage

private theorem powerRead_grants (s : Cpu) (auth : Authority) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : FieldReadBytes auth (s.regs.get .r13) 32) :
    observedDataGrants auth powerProbeLoad s := by
  apply fragmentDataGrants_fromObservations
  · intro instr member u
    simp only [powerProbeLoad, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  · intro event seen a member p region
    have hit : a ∈ (blockObservation powerProbeLoad s).flatMap (fun e => e.2.2) :=
      List.mem_flatMap.mpr ⟨event, seen, member⟩
    rw [blockObservation_eq_scalar, powerLoad_observed s i live index] at hit
    have exactRead : a = ⟨false, powerLimbAddress s i.val, 8⟩ := by simpa [powerLoadEvents] using hit
    rw [exactRead] at region
    obtain ⟨j, fit, address⟩ := region
    change j < 8 at fit
    subst p
    rw [exactRead]
    unfold powerLimbAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read (8 * (i.val / 64) + j) (by have := i.isLt; omega)

structure ProbePlacement (base : Val) (auth : Authority) (s : Cpu) (i : Fin 255) (e : Nat) : Prop where
  load : PowerAccess base auth (powerSquared s) powerProbeLoad
  shift : PointControlAccess powerImage base auth (powerProbeLoaded s) powerShift
  test : PowerAccess base auth (powerProbeShifted s) powerProbeTest
  path : PowerPath base auth (powerSquared s) (powerProbed s)
  pc : (powerProbed s).rip = base + (if e.testBit i.val then 138#64 else 156#64)
  live : (powerProbed s).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem probe_from_memory {base auth s} (i : Fin 255) (e : Nat)
    (text : loaded powerImage base (powerSquared s)) (code : CodeAuthority powerImage base auth)
    (pc : (powerSquared s).rip = base + 116#64) (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : FieldReadBytes auth ((powerSquared s).regs.get .r13) 32)
    (table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord e (i.val / 64)) :
    ProbePlacement base auth s i e := by
  let start := powerSquared s
  let loadedState := powerProbeLoaded s
  let shifted := powerProbeShifted s
  have loadedView := powerProbeLoad_effect start i live index
  have actual := shift_data loadedState loadedView.2.2.2.1
  have realShift : step Crypto.X25519.Invert.X86_64.shiftByCL loadedState = shifted := rfl
  have afterShift : shifted.ms = none := realShift ▸ actual.2.2.1
  have canonicalTarget : canonical (base + 156#64) = true := (code.code 156 (by decide +kernel)).1
  have endView := power_probe base s i e pc live index table canonicalTarget
  have atLoad : loadedState.rip = base + 131#64 := by rw [show loadedState.rip = _ from loadedView.1, pc, BitVec.add_assoc]; rfl
  have atShift : shifted.rip = base + 134#64 := by
    rw [← realShift, actual.2.1, atLoad, BitVec.add_assoc]
    rfl
  have loadPlace : PowerAccess base auth start powerProbeLoad :=
    fragmentPlacement_fromText (off := 116) (by decide +kernel) pc text code
      (powerRead_grants start auth i live index read) loadedView.2.2.2.1
  have loadedBytes := fragment_keepsText loadPlace code text
  have shiftedBytes : loaded powerImage base shifted := by
    unfold loaded at *
    rw [← realShift, actual.2.2.2]
    exact loadedBytes
  have shiftPlace : PointControlAccess powerImage base auth loadedState powerShift := by
    refine ⟨⟨131, by decide, atLoad, by decide +kernel⟩, loadedBytes, loadedView.2.2.2.1, .exponentShift, ⟨?_, by simp⟩⟩
    rintro p ⟨j, fit, eq⟩
    change j < 3 at fit
    subst p
    rw [atLoad, BitVec.add_assoc, ← BitVec.ofNat_add]
    have enough : 134 < Crypto.Keccak256.byteLength powerImage := by decide +kernel
    exact code.code _ (by omega)
  have testPlace : PowerAccess base auth shifted powerProbeTest :=
    fragmentPlacement_fromText (off := 134) (by decide +kernel) atShift shiftedBytes code
      (by exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩) endView.2
  exact ⟨loadPlace, shiftPlace, testPlace, .trans (.fragment (MachineSeedPath.fragment loadPlace))
    (.trans (.fromControl shiftPlace) (.fragment (MachineSeedPath.fragment testPlace))), endView.1, endView.2⟩


end Crypto.Ed25519.FePow.X86_64
