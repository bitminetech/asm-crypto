import Proofs.HKDFSHA256.ARM64ExpandGuard
import Proofs.HKDFSHA256.ARM64ExpandProfilePath

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64
  (Addr frameMem savedRegister writeWords writeWords_outside)
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxHeartbeats 2000000

namespace ProfileExpandCaller

variable {fast : Bool} {os : System} {base : Addr} {s : Arm64.State} {b : ExpandBuffers}
  {prk info : ByteList} {length : Nat} {authority : Authority}
  (c : ProfileExpandCaller fast os base s b prk info length authority)

include c

theorem localSlice (off n : Nat) :
    regionSlice b.stack (expandLower fast + off) n = ⟨localStack s + BitVec.ofNat 64 off, n⟩ := by
  rw [c.stackEq]
  exact expand_frame_local_slice fast s off n

theorem localRead (off n : Nat) (fit : off + n ≤ 192) :
    s.mem.canRead (localStack s + BitVec.ofNat 64 off) n = true := by
  have eq : b.stack.base + BitVec.ofNat 64 (expandLower fast + off) = localStack s + BitVec.ofNat 64 off :=
    congrArg Region.base (c.localSlice off n)
  rw [← eq]
  exact caller_region_read _ b.stack c.valid.stack (fun p h => (c.stackRead p h).2) _ _
    (by rw [c.stackBytes]; unfold expandFrameBytes; omega)

theorem localWrite (off n : Nat) (fit : off + n ≤ 192) :
    s.mem.canWrite (localStack s + BitVec.ofNat 64 off) n = true := by
  have eq : b.stack.base + BitVec.ofNat 64 (expandLower fast + off) = localStack s + BitVec.ofNat 64 off :=
    congrArg Region.base (c.localSlice off n)
  rw [← eq]
  exact caller_region_write _ b.stack c.valid.stack (fun p h => (c.stackWrite p h).2) _ _
    (by rw [c.stackBytes]; unfold expandFrameBytes; omega)

theorem savedSlice : savedFrame s = regionSlice b.stack (expandLower fast) 96 := by
  simpa only [savedFrame, Nat.add_zero, BitVec.add_zero] using (c.localSlice 0 96).symm

theorem savedInside (p : Addr) (present : (savedFrame s).Contains p) : b.stack.Contains p := by
  rw [c.savedSlice] at present
  exact regionSlice_inside _ _ _ c.valid.stack (by rw [c.stackBytes]; unfold expandFrameBytes; omega) p present

theorem savedValid : (savedFrame s).Valid := by
  rw [c.savedSlice]
  exact regionSlice_valid _ _ _ c.valid.stack (by rw [c.stackBytes]; unfold expandFrameBytes; omega)

theorem spillFrame (p : Addr) (outside : ¬ (savedFrame s).Contains p) :
    (frameMem s 192#64).cells p = s.mem.cells p := by
  change (writeWords s.mem (localStack s) (fun i => s.readReg64 (savedRegister i)) 12).cells p = s.mem.cells p
  exact writeWords_outside _ _ _ 12 _ (caller_outside_delta (savedFrame s) c.savedValid p outside)

def front : ExpandFront base s b prk info length (expandProfileCode fast os base) where
  valid := c.valid
  data := c.data
  pc := c.pc
  live := c.live
  executable := c.loaded
  stackAligned := c.aligned
  local_alignment := c.localAligned
  local_write := c.localWrite
  lengthAddress := congrArg ExpandBuffers.length c.buffers
  prkAddress := congrArg (fun x : ExpandBuffers => x.prk.base) c.buffers
  infoAddress := congrArg (fun x : ExpandBuffers => x.info.base) c.buffers
  scratchAddress := congrArg (fun x : ExpandBuffers => x.scratch.base) c.buffers
  outputAddress := congrArg (fun x : ExpandBuffers => x.output.base) c.buffers
  lengthRead := fun p h => (c.lengthRead p h).2
  infoRead := fun p h => (c.infoRead p h).2
  scratchRead := fun p h => (c.scratchRead p h).2
  outputHeaderRead := by
    simpa [regionSlice] using caller_region_read _ (regionSlice b.output 0 8)
      (regionSlice_valid _ _ _ c.valid.output c.data.outputMin)
      (fun p h => (c.outputHeaderRead p h).2) 0 8 (by change 8 ≤ 8; decide)
  saved_inside := c.savedInside
  spill_frame := c.spillFrame

def localMemory : ExpandLocalMemory base s b prk info length (expandProfileCode fast os base) where
  toExpandFront := c.front
  scratchWrite := fun p h => (c.scratchWrite p h).2
  outputWrite := fun p h => (c.outputWrite p h).2
  local_contains := by
    intro off inside
    have eq : b.stack.base + BitVec.ofNat 64 (expandLower fast + off) = localStack s + BitVec.ofNat 64 off :=
      congrArg Region.base (c.localSlice off 0)
    rw [← eq]
    exact caller_region_contains_offset _ c.valid.stack _ (by
      rw [c.stackBytes]
      unfold expandFrameBytes
      omega)
  local_read := c.localRead
  saved_valid := c.savedValid

end ProfileExpandCaller
end Crypto.HKDFSHA256.ARM64
