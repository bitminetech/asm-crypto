import Proofs.BlsFpFromBytes64.X86ChildGeometry

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFpMul.X86_64.StandardCall (savedBase)

theorem link_inside {base : Val} (c : Invocation profile base) (p : Val)
    (hit : (nestedLink c.cpu).Contains p) : (stack c.cpu).Contains p :=
  regionSlice_inside _ 56 8 c.stackValid (by change _ ≤ 264; decide) p hit

theorem link_region_valid {base : Val} (c : Invocation profile base) : (nestedLink c.cpu).Valid :=
  regionSlice_valid _ 56 8 c.stackValid (by change _ ≤ 264; decide)

theorem child_return_slot {base : Val} {s t u : Cpu} {i : Stage}
    (fixed : Pointers s t) (call : Entered i base t u) :
    u.regs.get .rsp = (nestedLink s).base := by
  rw [call.rsp, fixed.stack, nested_base, BitVec.sub_sub]
  rfl

theorem child_multiply_grants {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) :
    MontgomeryGrants profile c.authority (Image.mul.address base) u := by
  obtain ⟨dst, left, right⟩ := child_pointers fixed call
  have scratch : savedBase u = (childFrame c.cpu).base :=
    congrArg Region.base (child_stack_exact fixed call)
  have savedRead : CanRead (childFrame c.cpu) c.authority :=
    fun p hp => c.readStack p (child_frame_inside c p hp)
  have savedWrite : CanWrite (childFrame c.cpu) c.authority :=
    fun p hp => c.writeStack p (child_frame_inside c p hp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off width fits
    rw [left]
    exact read_window (child_left_valid c i) (child_left_read c i) off width (by rwa [child_left_size])
  · intro off width fits
    rw [right]
    exact read_window (child_right_valid c i) (child_right_read c i) off width (by rwa [child_right_size])
  · intro off width fits
    rw [dst]
    exact write_window (child_output_valid c i) (child_output_write c i) off width (by rwa [child_output_size])
  · intro off fits
    rw [scratch]
    exact read_window (child_frame_valid c) savedRead off 8 (by change _ ≤ 64; omega)
  · intro off fits
    rw [scratch]
    exact write_window (child_frame_valid c) savedWrite off 8 (by change _ ≤ 64; omega)
  · rw [child_return_slot fixed call]
    have allowed : CanRead (nestedLink c.cpu) c.authority := fun p hp => c.readStack p (link_inside c p hp)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using read_window (link_region_valid c) allowed 0 8 (by change 8 ≤ 8; decide)
  · intro off width lower upper
    have atPool : Image.mul.address base + BitVec.ofNat 64 off =
        (tableRegion base .mulModulus profile).base + BitVec.ofNat 64 (off - profile.modulusOffset) := by
      rw [tableRegion, modulusAddress, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lower]
    rw [atPool]
    exact read_window (c.tableValid .mulModulus) (c.readTable .mulModulus) _ _ (by change _ ≤ 56; omega)

end Crypto.BlsFpFromBytes64.X86_64
