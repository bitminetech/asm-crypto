import Proofs.KzgCosetFft.ARMShiftCall
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

structure Shifting {base : Word} {s : State} (c : Invocation base s) (env : Environment base s)
    (u : State) (tick : Nat) (m : BitVec 32) : Prop where
  h : ShiftEntry base s u
  image : ShiftImage base s

variable {base : Word} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : BitVec 32} (a : Shifting c env u tick m)

def Shifting.child : ShiftVals.ARM64.Invocation (shiftBase base) := a.h.call c a.image

def Shifting.Run (events : List InstructionObservation) (out : State) :=
  ShiftVals.ARM64.Nested.Run (parent := scope base s) a.child env tick m events out

include a
theorem Shifting.pair {t v : State} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : BitVec 32} (b : Shifting d e v n z)
    (sp : s.sp = t.sp) (req : args s = args t) :
    ∃ x y events, a.Run events x ∧ b.Run events y ∧
      events.length ≤ ShiftVals.ARM64.instructionBound (args s).n := by
  have dir : backward s = backward t := congrArg Request.inverse req
  have same : ShiftVals.ARM64.SamePublic a.child.borrowed b.child.borrowed := by
    refine ⟨congrArg Request.n req,?_,?_,?_,?_,?_⟩
    · change u.sp = v.sp
      rw [a.h.stack,b.h.stack,localStack,localStack,sp]
    · change u.readReg64 .x0 = v.readReg64 .x0
      rw [a.h.vals,b.h.vals,req]
    · change u.readReg64 .x1 = v.readReg64 .x1
      rw [a.h.count,b.h.count,req]
    · change u.readReg64 .x2 = v.readReg64 .x2
      rw [a.h.source,b.h.source,dir]
    · change u.readReg64 .lr = v.readReg64 .lr
      rw [a.h.link,b.h.link,dir]
  obtain ⟨_,_,events,bound,left,right,rx,ry⟩ := ShiftVals.ARM64.paired same
  obtain ⟨_,leftRun⟩ := ShiftVals.ARM64.Nested.run (parent := scope base s) a.child env tick m
    (a.h.protect c) (a.h.use c) left rx
  obtain ⟨_,rightRun⟩ := ShiftVals.ARM64.Nested.run (parent := scope base t) b.child e n z
    (b.h.protect d) (b.h.use d) right ry
  exact ⟨_,_,events,leftRun,rightRun,bound.le⟩

variable {events : List InstructionObservation} (run : a.Run events out)
include run

theorem Shifting.Run.shifted : Shifted (args s) u.mem out.mem := by
  intro i hi
  have y := run.result.values i hi
  change (readLimbs out.mem (valueArea (u.readReg64 .x0) (args s).n i).base).value =
    encodeValue (decodeValue (readLimbs u.mem (valueArea (u.readReg64 .x0) (args s).n i).base).value *
      Fr.powNat (decodeValue (readLimbs u.mem (ShiftVals.ARM64.factorArea u).base).value) i) at y
  rw [a.h.factor_value c,a.h.vals] at y
  exact y

theorem Shifting.Run.keep (p : Word) (held : (scope base s).protected p)
    (stack : ¬(ShiftVals.ARM64.frameArea u).Contains p) (data : ¬(poly s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept p held (fun hit => hit.elim stack (fun y => data (a.h.state ▸ y)))

theorem Shifting.Run.saved (p : Word) (hit : (savedArea s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.keep a p (.inr (.inl (c.saved_inside p hit))) (a.h.stack_away c p hit)
    (fun q => c.stackPoly p ⟨c.saved_inside p hit,q⟩)

theorem Shifting.Run.fixed {r : Region} (l : r ∈ fixedRegions base s) (p : Word) (hit : r.Contains p) :
    out.mem.cells p = s.mem.cells p :=
  (run.keep a p (.inl ⟨_,l,hit⟩) (fun f => c.stackFixed r l p ⟨a.h.stack_inside c p f,hit⟩)
    (fun q => c.polyFixed r l p ⟨q,hit⟩)).trans (a.h.fixed r l p hit)

end Crypto.Kzg.CosetFft.ARM64
