import Proofs.BlsG2Uncompress.RISCVRootRoute

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (Region)
open Crypto.BlsFpFromBytes.StandardRISCV64 (stack_sub)

structure FrameLimits (s : CPU) : Prop where
  below : 1424 ≤ (s.reg 2#5).toNat
  above : (s.reg 2#5).toNat + 400 ≤ 2^64

def outsideWork (s : CPU) (p : Addr) : Prop :=
  p.toNat < (s.reg 2#5).toNat - 1424 ∨ (s.reg 2#5).toNat + 400 ≤ p.toNat

def WorkFrame (s a b : CPU) : Prop :=
  ∀ p, outsideWork s p → b.mem.cells p = a.mem.cells p

theorem WorkFrame.trans (front : WorkFrame s a b) (back : WorkFrame s b t) : WorkFrame s a t :=
  fun p hp => (back p hp).trans (front p hp)

theorem caller_limits (memory : CallerMemory s) : FrameLimits (finiteEntry s) := by
  have room := memory.room
  have base := finite_entry_stack_base memory
  constructor <;> omega

theorem outside_saved (memory : CallerMemory s) {p : Addr}
    (away : ¬(callerStack s).Contains p ∨ (captureSavedRegion s).Contains p) :
    outsideWork (finiteEntry s) p := by
  have room := memory.room
  change ¬((callerStack s).base.toNat ≤ p.toNat ∧ p.toNat < (callerStack s).base.toNat + 1936) ∨
    ((captureSavedRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (captureSavedRegion s).base.toNat + 104) at away
  rw [caller_stack_base memory, saved_region_base memory] at away
  rw [outsideWork, finite_entry_stack_base memory]
  omega

theorem outside_stack {p : Addr} (limits : FrameLimits s) (away : outsideWork s p)
    (width : Nat) (fits : width ≤ 1424) :
    ¬(Region.mk (s.reg 2#5 - BitVec.ofNat 64 width) width).Contains p := by
  have room := limits.below
  unfold outsideWork at away
  simp only [Region.Contains, stack_sub width (by omega : width ≤ (s.reg 2#5).toNat)]
  omega

theorem outside_slot {p : Addr} (limits : FrameLimits s) (away : outsideWork s p)
    (off len : Nat) (fits : off < 400 ∧ off + len ≤ 400) :
    ¬(Region.mk (s.reg 2#5 + BitVec.ofNat 64 off) len).Contains p := by
  have room := limits.above
  unfold outsideWork at away
  have sum : (s.reg 2#5 + BitVec.ofNat 64 off).toNat = (s.reg 2#5).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  simp only [Region.Contains, sum]
  omega

theorem Parsing.work (path : Parsing base s high events t) (initial : ParseStart base s)
    (limits : FrameLimits s) : WorkFrame s s t := by
  intro p away
  apply path.outside initial
  have room := limits.below
  unfold outsideWork at away
  simp only [finiteParserWorking, Region.Contains,
    stack_sub 240 (by omega : 240 ≤ (s.reg 2#5).toNat)]
  omega

theorem SquareStep.work (path : SquareStep base a events b) (anchor : Anchored s a)
    (limits : FrameLimits s) : WorkFrame s a b := by
  cases path with
  | run _ call =>
    intro p away
    have arg := entered_effect .square base a
    rw [← arg.memory]
    apply call.outside
    rintro (dest | spill)
    · apply outside_slot limits away 192 96 (by decide)
      change (Region.mk ((entered .square base a).reg 11#5) 96).Contains p at dest
      rw [arg.second] at dest
      simpa only [CallSite.second, anchor.stack] using dest
    · apply outside_stack limits away 384 (by decide)
      change (Region.mk ((entered .square base a).reg 2#5 - 384#64) 384).Contains p at spill
      rw [arg.stack, anchor.stack] at spill
      exact spill

theorem CubeStep.work (path : CubeStep base a events b) (anchor : Anchored s a)
    (limits : FrameLimits s) : WorkFrame s a b := by
  cases path with
  | run _ call =>
    intro p away
    have arg := entered_effect .cube base a
    rw [← arg.memory]
    apply call.outside
    rintro (dest | spill)
    · apply outside_slot limits away 288 96 (by decide)
      change (Region.mk ((entered .cube base a).reg 12#5) 96).Contains p at dest
      rw [arg.third] at dest
      simpa only [CallSite.third, anchor.stack] using dest
    · apply outside_stack limits away 304 (by decide)
      change (Region.mk ((entered .cube base a).reg 2#5 - 304#64) 304).Contains p at spill
      rw [arg.stack, anchor.stack] at spill
      exact spill

theorem AddStep.work (path : AddStep base a events b) (anchor : Anchored s a)
    (limits : FrameLimits s) : WorkFrame s a b := by
  cases path with
  | run _ call =>
    intro p away
    have arg := entered_effect .add base a
    rw [← arg.memory]
    apply call.outside
    rintro (spill | dest)
    · apply outside_stack limits away 32 (by decide)
      change (Region.mk ((entered .add base a).reg 2#5 - 32#64) 32).Contains p at spill
      rw [arg.stack, anchor.stack] at spill
      exact spill
    · apply outside_slot limits away 192 96 (by decide)
      change (Region.mk ((entered .add base a).reg 12#5) 96).Contains p at dest
      rw [arg.third] at dest
      simpa only [CallSite.third, anchor.stack] using dest

theorem RootStep.work (path : RootStep base a events b) (anchor : Anchored s a)
    (limits : FrameLimits s) : WorkFrame s a b := by
  cases path with
  | @run _ _ _ u _ call _ =>
    intro p away
    obtain ⟨stack, _, dst, _, mem⟩ := root_arguments base a
    rw [afterRoot, (route_status .sqrt u).memory, ← mem]
    apply call.outside
    rintro (spill | dest)
    · apply outside_stack limits away 1424 (by decide)
      change (Region.mk ((rootEntry base a).reg 2#5 - 1424#64) 1424).Contains p at spill
      rw [stack, anchor.stack] at spill
      exact spill
    · apply outside_slot limits away 96 96 (by decide)
      change (Region.mk ((rootEntry base a).reg 11#5) 96).Contains p at dest
      rw [dst, anchor.stack] at dest
      exact dest

#print axioms WorkFrame.trans
#print axioms caller_limits
#print axioms outside_saved
#print axioms outside_stack
#print axioms outside_slot
#print axioms Parsing.work
#print axioms SquareStep.work
#print axioms CubeStep.work
#print axioms AddStep.work
#print axioms RootStep.work

end Crypto.BlsG2Uncompress.RISCV64
