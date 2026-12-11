import Proofs.BlsFpFromBytes64.X86ChildAccess
import Proofs.BlsFpMul.X86StandardCall

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpMul.X86_64.StandardCall (savedBase pushed_byte modulusAddress constantWord)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

abbrev childPushed := Crypto.BlsFpMul.X86_64.StandardCall.afterSave

attribute [local irreducible] byteView Crypto.BlsFpMul.X86_64.StandardCall.afterSave

set_option maxHeartbeats 8000000 in
private theorem saved_frame_byte (u : Cpu) (p : Val)
    (valid : (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion u).Valid)
    (outside : ¬(Crypto.BlsFpMul.X86_64.StandardCall.stackRegion u).Contains p) :
    (byteView (childPushed u).mem).cells p = (byteView u.mem).cells p := by
  exact pushed_byte u p (Nat.le_trans (by decide : 56 ≤ 64)
    (caller_outside_delta (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion u) valid p outside))

theorem pushed_preserves {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) {r : Region}
    (apart : (childFrame c.cpu).Disjoint r) (p : Val) (present : r.Contains p) :
    (byteView (childPushed u).mem).cells p = (byteView u.mem).cells p := by
  have frame : Crypto.BlsFpMul.X86_64.StandardCall.stackRegion u = childFrame c.cpu :=
    child_stack_exact (base := base) (s := c.cpu) (t := t) (u := u) (i := i) fixed call
  apply saved_frame_byte
  · rw [frame]
    exact child_frame_valid c
  · rw [frame]
    exact fun hit => apart p ⟨hit, present⟩

theorem pushed_qword {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) {r : Region}
    (valid : r.Valid) (apart : (childFrame c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (childPushed u).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      u.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply pushed_preserves c fixed call apart
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := j.isLt; omega)

theorem return_word {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (call : Entered i base t u) :
    u.mem.readSize .q (u.regs.get .rsp) = base + BitVec.ofNat 64 (i.callOffset + 5) := by
  rw [call.rsp, call.mem]
  exact Crypto.X86_64.read64_write64 ..

theorem return_canonical {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (call : Entered i base t u) :
    canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := by
  rw [return_word c call]
  have fits : i.callOffset + 5 < Crypto.Keccak256.byteLength x86Instructions := by
    cases i <;> decide +kernel
  exact ((c.codeAuthority .wrapper).code _ fits).1

end Crypto.BlsFpFromBytes64.X86_64
