import Proofs.BlsFp2Inverse.X86MulStage
import Proofs.BlsFp2Sqrt.X86ScalarOperands
import Proofs.BlsFp2Inverse.X86FieldGrants

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp2Inverse.X86_64 (region_access)
open Crypto.BlsFpMul.X86_64 (CallGrants savedBase scratchRegion)

set_option maxRecDepth 18000

def multiplyStack (s : Cpu) : Region := regionSlice (frame s) 952 64

theorem multiply_stack {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : BlsFpMul.X86_64.stackRegion entry = multiplyStack c.cpu := by
  unfold BlsFpMul.X86_64.stackRegion savedBase multiplyStack
  rw [reg.stack]
  change (⟨(frame c.cpu).base + 1016#64 - 8#64 - 56#64, 64⟩ : Region) =
    ⟨(frame c.cpu).base + 952#64, 64⟩
  congr 1
  bv_omega

theorem operand_size (base : Val) (s : Cpu) (p : Pointer) : (operandArea base s p).bytes = 48 := by
  cases p <;> rfl

theorem right_size (base : Val) (s : Cpu) (i : Site) : (rightArea base s i).bytes = 48 := by
  unfold rightArea
  split
  · rfl
  · exact operand_size _ _ _

theorem nested_stack_base {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) : entry.regs.get .rsp = (nestedReturn c.cpu).base := by
  rw [reg.stack]
  change (frame c.cpu).base + 1016#64 - 8#64 = (frame c.cpu).base + 1008#64
  bv_omega

theorem multiply_grants {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) (atChild : ScalarAt c i entry) : BlsFp2Inverse.X86_64.MulGrants build.adx c.authority (multiplyAt base) entry := by
  have left := operand_readable c (site i).firstArg
  have right := scalar_right_readable c i
  have stack := multiply_stack reg
  have scratchBase : savedBase entry = (multiplyStack c.cpu).base := congrArg Region.base stack
  have stackValid : (multiplyStack c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 952 + 64 ≤ 1264; decide)
  have spillInside (p : Val) (h : (multiplyStack c.cpu).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 952 + 64 ≤ 1264; decide) p h
  have retValid : (nestedReturn c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide)
  cases build with
  | mk fast =>
    letI : SqrtBuild := ⟨fast⟩
    cases fast <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro off width fit
      rw [atChild.lhs]
      exact region_access _ left.extent false left.read off width (by rwa [operand_size])
    · intro off width fit
      rw [atChild.rhs]
      exact region_access _ right.extent false right.read off width (by rwa [right_size])
    · intro off width fit
      rw [atChild.dst]
      exact region_access _ (slot_valid c _) true (fun p h => c.stackWrite p (slot_inside c _ p h)) off width fit
    · intro off fit
      change BlsFpMul.X86_64.StandardCall.DataPermitted c.authority { write := false, address := savedBase entry + BitVec.ofNat 64 off, bytes := 8 }
      rw [scratchBase]
      exact region_access _ stackValid false (fun p h => c.stackRead p (spillInside p h)) off 8
        (by change off + 8 ≤ 64; omega)
    · intro off fit
      change BlsFpMul.X86_64.StandardCall.DataPermitted c.authority { write := true, address := savedBase entry + BitVec.ofNat 64 off, bytes := 8 }
      rw [scratchBase]
      exact region_access _ stackValid true (fun p h => c.stackWrite p (spillInside p h)) off 8
        (by change off + 8 ≤ 64; omega)
    · rw [nested_stack_base reg]
      have grant := region_access _ retValid false (fun p h => c.stackRead p
        (regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide) p h))
        0 8 (by change 0 + 8 ≤ 8; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
    · intro off width smaller larger
      have address : multiplyAt base + BitVec.ofNat 64 off =
          (poolArea base).base + BitVec.ofNat 64 (off - BlsFpMul.Standard.x86ModulusOffset) := by
        change _ = BlsFpPow.X86_64.Standard.calleeBase false (powerAt base) + BitVec.ofNat 64 BlsFpMul.Standard.x86ModulusOffset + _
        rw [show BlsFpPow.X86_64.Standard.calleeBase false (powerAt base) = multiplyAt base from power_product base]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le smaller]
      rw [address]
      exact region_access _ c.pool.extent false c.pool.read _ _
        (by change off - BlsFpMul.Standard.x86ModulusOffset + width ≤ 56; omega)

    · intro off width fit
      rw [atChild.lhs]
      exact region_access _ left.extent false left.read off width (by rwa [operand_size])
    · intro off width fit
      rw [atChild.rhs]
      exact region_access _ right.extent false right.read off width (by rwa [right_size])
    · intro off width fit
      rw [atChild.dst]
      exact region_access _ (slot_valid c _) true (fun p h => c.stackWrite p (slot_inside c _ p h)) off width fit
    · intro off fit
      change BlsFpMul.X86_64.ADX.DataPermitted c.authority { write := false, address := savedBase entry + BitVec.ofNat 64 off, bytes := 8 }
      rw [scratchBase]
      exact region_access _ stackValid false (fun p h => c.stackRead p (spillInside p h)) off 8
        (by change off + 8 ≤ 64; omega)
    · intro off fit
      change BlsFpMul.X86_64.ADX.DataPermitted c.authority { write := true, address := savedBase entry + BitVec.ofNat 64 off, bytes := 8 }
      rw [scratchBase]
      exact region_access _ stackValid true (fun p h => c.stackWrite p (spillInside p h)) off 8
        (by change off + 8 ≤ 64; omega)
    · rw [nested_stack_base reg]
      have grant := region_access _ retValid false (fun p h => c.stackRead p
        (regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide) p h))
        0 8 (by change 0 + 8 ≤ 8; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
    · intro off width smaller larger
      have address : multiplyAt base + BitVec.ofNat 64 off =
          (poolArea base).base + BitVec.ofNat 64 (off - BlsFpMul.Standard.x86ADXModulusOffset) := by
        change _ = BlsFpPow.X86_64.Standard.calleeBase true (powerAt base) + BitVec.ofNat 64 BlsFpMul.Standard.x86ADXModulusOffset + _
        rw [show BlsFpPow.X86_64.Standard.calleeBase true (powerAt base) = multiplyAt base from power_product base]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le smaller]
      rw [address]
      exact region_access _ c.pool.extent false c.pool.read _ _
        (by change off - BlsFpMul.Standard.x86ADXModulusOffset + width ≤ 56; omega)

theorem addition_grants {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) (atChild : ScalarAt c i entry) :
    BlsFpAdd.X86_64.Standard.EntryGrants (additionAt base) c.authority entry := by
  have left := operand_readable c (site i).firstArg
  have right := scalar_right_readable c i
  have retValid : (nestedReturn c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide)
  refine ⟨(c.codeRights .addition).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j fits
    simp only [atChild.lhs]
    exact left.read _ (caller_region_contains_offset _ left.extent j (by rwa [operand_size]))
  · intro j fits
    simp only [atChild.rhs]
    exact right.read _ (caller_region_contains_offset _ right.extent j (by rwa [right_size]))
  · intro j fits
    exact c.addLiteral.read _ (caller_region_contains_offset _ c.addLiteral.extent j fits)
  · intro j fits
    simp only [atChild.dst]
    exact c.stackWrite _ (slot_inside c _ _ (caller_region_contains_offset _ (slot_valid c _) j fits))
  · intro j fits
    simp only [atChild.dst]
    exact c.stackRead _ (slot_inside c _ _ (caller_region_contains_offset _ (slot_valid c _) j fits))
  · intro j fits
    simp only [nested_stack_base reg]
    exact c.stackRead _ (regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide) _
      (caller_region_contains_offset _ retValid j fits))

end Crypto.BlsFp2Sqrt.X86_64
