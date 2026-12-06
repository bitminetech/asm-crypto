import Proofs.AES128GCMAD.RISCVFirstMaterial
import Proofs.AES128GCMAD.RISCVPlatform

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.AES128CTR.RISCV64 (observations run_core runDecoded)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack wrapperSavedMemory wrapperReturn WrapperReturnResult
  wrapper_return_effect wrapper_saved_base)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 11000 in
private theorem restore_code : checkFragment 0x278 returnCode = true := by decide +kernel

set_option maxRecDepth 11000 in
theorem saved_byte_location {base : Addr} (call : Invocation base) (i : Fin 13) (j : Fin 8) :
    let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (callStack call.cpu).Contains p ∧ ¬(workingRegion call.cpu).Contains p := by
  let saved := regionSlice (callStack call.cpu) 1488 104
  have region := stack_slot call 1488 104 (by decide)
  have p : savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      saved.base + BitVec.ofNat 64 (8 * i.val + j.val) := by
    simp only [saved, regionSlice, saved_address, BitVec.ofNat_add, BitVec.add_assoc]
  have fit : 8 * i.val + j.val < 104 := by have := i.isLt; have := j.isLt; omega
  have hit : saved.Contains (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) :=
    p ▸ caller_region_contains_offset _ region.1 _ fit
  refine ⟨region.2 _ hit, ?_⟩
  exact fun working => regionSlices_disjoint _ 0 1488 1488 104 call.stackAccess.valid (by decide)
    (by change 1488 + 104 ≤ 1600; decide) _ ⟨working, hit⟩

set_option maxRecDepth 11000 in
theorem restore_native {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0x278)
    (stack : s.reg 2#5 = wrapperStack call.cpu)
    (frame : ∀ (i : Fin 13) (j : Fin 8),
      let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      s.mem.cells p = (wrapperSavedMemory call.cpu).cells p) :
    Serial base s (observations returnCode s) (wrapperReturn s) ∧
      WrapperReturnResult call.cpu s (wrapperReturn s) := by
  have rights (i : Fin 13) : s.mem.canRead (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)
    have aligned : p.toNat % 8 = 0 := by
      change (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
      rw [wrapper_saved_base, BitVec.add_assoc, ← show BitVec.ofNat 64 816 = 816#64 from rfl,
        ← BitVec.ofNat_add]
      exact aligned_offset _ _ 8 (by decide) (by have h := workspace_aligned call; omega) (by omega)
    have before : (Access.read p .double).permitted call.cpu.mem = true := by
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and]
      exact saved_read call i
    simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and] using
      path.keeps_grant (.read p .double) before
  have run := wrapper_segment call path restore_code pc (return_grants call stack rights)
  have state : (runDecoded returnCode s) = wrapperReturn s := by
    rw [returnCode, run_core]
    rfl
  exact ⟨state ▸ run, wrapper_return_effect call.cpu s stack call.link frame⟩

end Crypto.AES128GCMAD.RISCV64
