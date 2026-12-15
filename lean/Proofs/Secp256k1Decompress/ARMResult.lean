import Proofs.Secp256k1Decompress.ARMWritePath
import Proofs.Secp256k1Decompress.Output

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Base.ByteOrder (toBE)

open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.HMACSHA256 (regionSlices_disjoint)

def agrees (s : State) (code : BitVec 64) (m : Arm64.Memory) :=
  matchesOutput (reference (inputBytes s)) code (outputBuffer s) s.mem m

structure Result (base : BitVec 64) (s t : State) : Prop where
  stack : t.sp = (localsArea s).base
  next : t.pc = base + 148#64
  unchanged : ∀ p, ¬(stackBuffer s).Contains p → ¬(outputBuffer s).Contains p →
    t.mem.cells p = s.mem.cells p
  spills : savedIntact s t
  value : agrees s (t.readReg64 .x0) t.mem
  live : t.status = .Running

attribute [local irreducible] agrees matchesOutput LiftX.lift reference inputBytes

theorem Invocation.rejected {base : BitVec 64} {s : State} (c : Invocation base s) {u : State}
    (r : Tested base s u) (bad : LiftX.lift (inputBytes s) = none) : Result base s u := by
  obtain ⟨status,pc⟩ := r.reject bad
  refine ⟨r.stack,pc,fun p h _ => r.frame p h,r.saved,?_,r.live⟩
  simp only [agrees,reference_eq,bad,Option.map_none,matchesOutput]
  exact ⟨status,fun p h => r.frame p (fun hit => c.stackOutput p ⟨hit,h⟩)⟩

theorem Invocation.next_coordinate {base : BitVec 64} {s : State} (c : Invocation base s) {u v : State} {xy}
    (r : Converted base s u xy) (x : Stored base s u v false) :
    current u false = xy.1 ∧ current v true = xy.2 := by
  constructor
  · unfold current; rw [r.stack]; exact r.x
  · have valid : (localsArea s).Valid :=
      regionSlice_valid _ _ _ c.stackRead.valid (by change 480 + 160 ≤ 736; decide)
    have within := regionSlice_inside (stackBuffer s) 480 160 c.stackRead.valid (by change 480 + 160 ≤ 736; decide)
    have same (p : BitVec 64) (hit : (localsArea s).Contains p) :
        v.mem.cells p = u.mem.cells p :=
      x.outside p (fun bad => c.stackOutput p ⟨within p hit,c.written_inside false p bad⟩)
    have eq := read_limbs_on valid same 128 (by change 160 ≤ 160; decide)

    unfold current
    rw [x.pos.stack]
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans r.y

theorem Invocation.both_coordinates {base : BitVec 64} {s : State} (c : Invocation base s) {u v w : State} {xy}
    (r : Converted base s u xy) (x : Stored base s u v false) (y : Stored base s v w true) :
    ∀ i : Fin 64, w.mem.read8 ((outputBuffer s).base + BitVec.ofNat 64 i.val) =
      ((encode xy).get i).toBitVec := by
  obtain ⟨first,second⟩ := c.next_coordinate r x
  have apart : (written s false).Disjoint (written s true) :=
    regionSlices_disjoint (outputBuffer s) 0 32 32 32 c.output.valid (by decide) (by change 64 ≤ 64; decide)
  apply combine
  · intro i
    have inside := caller_region_contains_offset _ (c.written_valid false) i.val (show i.val < 32 from i.isLt)
    have eq := x.value i
    rw [first] at eq
    have byte := (read8_of_cell _ (y.outside _ (fun bad => apart _ ⟨inside,bad⟩))).trans eq
    have zero : (written s false).base = (outputBuffer s).base := BitVec.add_zero _
    rw [zero] at byte
    exact byte
  · intro i
    have eq := y.value i
    rw [second] at eq
    exact eq

end Crypto.Secp256k1.Decompress.ARM64
