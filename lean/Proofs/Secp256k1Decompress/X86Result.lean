import Proofs.Secp256k1Decompress.X86WritePath
import Proofs.Secp256k1Decompress.Output

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (toBE)

open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.HMACSHA256 (regionSlices_disjoint)

def agrees (s : Cpu) (code : BitVec 64) (m : Arm64.Memory) :=
  matchesOutput (reference (inputBytes s)) code (outputBuffer s) (byteView s.mem) m

structure Result (base : BitVec 64) (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = (localsArea s).base
  next : t.rip = base + 193#64
  unchanged : ∀ p, ¬(stackBuffer s).Contains p → ¬(outputBuffer s).Contains p →
    (byteView t.mem).cells p = (byteView s.mem).cells p
  spills : savedIntact s t
  value : agrees s (t.regs.get .rax) (byteView t.mem)
  live : t.ms = none

attribute [local irreducible] agrees matchesOutput LiftX.lift reference inputBytes

theorem Invocation.rejected {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu}
    (r : Tested base s u) (bad : LiftX.lift (inputBytes s) = none) : Result base s u := by
  obtain ⟨status,pc⟩ := r.reject bad
  refine ⟨r.stack,pc,fun p h _ => r.frame p h,r.saved,?_,r.live⟩
  simp only [agrees,reference_eq,bad,Option.map_none,matchesOutput]
  exact ⟨status,fun p h => r.frame p (fun hit => c.stackOutput p ⟨hit,h⟩)⟩

theorem Invocation.next_coordinate {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v : Cpu} {xy}
    (r : Converted base s u xy) (x : Stored base s u v false) :
    current u false = xy.1 ∧ current v true = xy.2 := by
  constructor
  · unfold current; rw [r.stack]; exact r.x
  · have valid : (localsArea s).Valid :=
      regionSlice_valid _ _ _ c.stackRead.extent (by change 472 + 160 ≤ 688; decide)
    have within := regionSlice_inside (stackBuffer s) 472 160 c.stackRead.extent (by change 472 + 160 ≤ 688; decide)
    have same (p : BitVec 64) (hit : (localsArea s).Contains p) :
        (byteView v.mem).cells p = (byteView u.mem).cells p :=
      x.outside p (fun bad => c.stackOutput p ⟨within p hit,c.written_inside false p bad⟩)
    have eq := read_limbs_on valid same 128 (by change 160 ≤ 160; decide)
    simp only [← read_view] at eq
    unfold current
    rw [x.pos.stack]
    exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans r.y

theorem Invocation.both_coordinates {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v w : Cpu} {xy}
    (r : Converted base s u xy) (x : Stored base s u v false) (y : Stored base s v w true) :
    ∀ i : Fin 64, (byteView w.mem).read8 ((outputBuffer s).base + BitVec.ofNat 64 i.val) =
      ((encode xy).get i).toBitVec := by
  obtain ⟨first,second⟩ := c.next_coordinate r x
  have apart : (written s false).Disjoint (written s true) :=
    regionSlices_disjoint (outputBuffer s) 0 32 32 32 c.output.extent (by decide) (by change 64 ≤ 64; decide)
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

end Crypto.Secp256k1.Decompress.X86_64
