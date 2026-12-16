import Proofs.KzgExtendedCells.ARMEncodeCall
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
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
open Crypto.Kzg.BatchInverse (slot)
open Crypto.Kzg.Fft (cells Represents)
open EthLib.Cryptography.Bls (Fr)

structure Encoding {base : Word} {s : State} (c : Invocation base s) (env : Environment base s)
    (u : State) (i : Nat) (tick : Nat) (m : BitVec 32) : Prop where
  h : EncoderEntry base s u i
  image : EncoderImage base s

variable {base : Word} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m : BitVec 32} (a : Encoding c env u i tick m)

def Encoding.child : FrToBytes.ARM64.Invocation (encodeBase base) := a.h.call c a.image
def Encoding.Run (events : List InstructionObservation) (out : State) :=
  FrToBytes.ARM64.Nested.Run (parent := scope base s) a.child env tick m events out

include a
theorem Encoding.pair {t v : State} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : BitVec 32} (b : Encoding d e v i n z)
    (stack : s.sp = t.sp) (arr : poly s = poly t) (dst : output s = output t) :
    ∃ x y events, a.Run events x ∧ b.Run events y := by
  have same : FrToBytes.ARM64.SamePublic a.child b.child := by
    refine ⟨?_,?_,?_,?_⟩
    · change u.sp = v.sp
      rw [a.h.stack,b.h.stack,localStack,localStack,stack]
    · change u.readReg64 .x0 = v.readReg64 .x0
      rw [a.h.source,b.h.source,arr]
    · change u.readReg64 .x1 = v.readReg64 .x1
      rw [a.h.target,b.h.target,dst]
    · change u.readReg64 .lr = v.readReg64 .lr
      rw [a.h.link,b.h.link]
  obtain ⟨left,_,leftRun⟩ := FrToBytes.ARM64.Nested.run (parent := scope base s) a.child env tick m
    (a.h.protect c) (a.h.use c)
  obtain ⟨right,_,rightRun⟩ := FrToBytes.ARM64.Nested.run (parent := scope base t) b.child e n z
    (b.h.protect d) (b.h.use d)
  have eq := FrToBytes.ARM64.Nested.public_events same leftRun.fixed rightRun.fixed
  subst right
  exact ⟨_,_,_,leftRun,rightRun⟩

variable {events : List InstructionObservation} (run : a.Run events out)
include run

theorem Encoding.Run.advance {x : Vector Fr 8192}
    (data : Represents (cells (poly s) u.mem) x) (w : Written (output s) u.mem x i) :
    Written (output s) out.mem x (i+1) := by
  apply Written.advance c.outputValid rfl w a.h.fit data
  · rw [cells,cells,← a.h.input_eq,← a.h.output_eq]
    exact run.result.bytes
  · intro p hp off
    have held : (scope base s).protected p := .inr (.inr (.inr (.inr hp)))
    have noStack (f : (FrToBytes.ARM64.stackRegion u).Contains p) : False :=
      c.stackOutput p ⟨a.h.stack_inside c p f,hp⟩
    have noOut (q : (FrToBytes.ARM64.outputRegion u).Contains p) : False := off (a.h.output_eq ▸ q)
    exact (run.kept p held (fun hit => hit.elim noStack noOut))

theorem Encoding.Run.preserve (p : Word) (hp : (scope base s).protected p)
    (stack : ¬(FrToBytes.ARM64.stackRegion u).Contains p) (outputOff : ¬(output s).Contains p) :
    out.mem.cells p = u.mem.cells p := by
  have noOut (q : (FrToBytes.ARM64.outputRegion u).Contains p) : False := outputOff (a.h.output_inside c p q)
  exact run.kept p hp (fun hit => hit.elim stack noOut)

end Crypto.Kzg.ExtendedCells.ARM64
