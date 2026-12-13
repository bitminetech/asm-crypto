import Proofs.HKDFSHA256.ARM64ExpandLoop
import Proofs.HMACSHA256.ARM64Bounds

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution KeyWholeTrace keyStepBound key_trace_step_bound
  rangeEvents routineAddress key keyWorkspace keyOutput entry finish savedRegister shaAddress frameMem
  key_execution_from_caller)

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

structure ExpandKeyResult (base : Addr) (b : ExpandBuffers) (s out : Arm64.State)
    (prk info : ByteList) (length : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0x7c#64
  sp : out.sp = localStack s
  live : out.status = .Running
  params : ExpandParameters b out length
  count : out.readReg64 .x25 = BitVec.ofNat 64 info.bytes.size
  block : ∀ i : Fin 64, out.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  spills : ∀ p, (savedFrame s).Contains p → out.mem.cells p = (frameMem s 192#64).cells p
  frame : ∀ p, ¬ b.stack.Contains p → out.mem.cells p = s.mem.cells p

private theorem preserved_slots : ∀ k : Fin 7, savedRegister (2 + k.val) = .gpr (BitVec.ofNat 5 (19 + k.val)) := by
  decide +kernel

theorem ExpandCall.normalize_key {base s b prk info length checked events} (c : ExpandCall base s b prk info length)
    (preflight : LinkedExecution base s events checked) (ready : PreflightResult base b s checked prk info length)
    (ok : expandStatus b prk info length = 0) :
    ∃ out observations, LinkedExecution base checked observations out ∧
      observations.length ≤ 3 + keyStepBound prk.bytes.size ∧ ExpandKeyResult base b s out prk info length ∧
      ∃ sub, observations = rangeEvents expand 0x70 3 checked ++ sub ∧
        KeyWholeTrace base (keyArguments base checked) prk sub := by
  have destination := ready.destination
  rw [ok] at destination
  let called := keyArguments base checked
  have decided := expand_key_arguments base checked destination.1
  have setup := expand_range destination.1 (by decide) (preflight.keeps_code _ c.executable)
    (by decide +kernel) decided ready.live
  have through := preflight.append setup.1
  have stack : called.sp = localStack s := ready.sp
  have input : called.readReg64 .x0 = b.prk.base := ready.params.prk
  have output : called.readReg64 .x1 = localStack s + 96#64 := congrArg (· + 96#64) stack
  have typed : EncodedByteList called.mem (called.readReg64 .x0) prk := by
    rw [input, show called.mem = _ from ready.memory]
    apply c.data.prkBytes.preserved c.data.prkLayout c.data.prkFits c.valid.prk
    intro p inside
    exact c.spill_frame p (fun onStack => c.valid.stackInput.1 p ⟨c.saved_inside p onStack, inside⟩)
  have grants := c.key_resources through stack input output
  obtain ⟨out, actual, keyRun, retSP, retPC, live, _, _, regs, normalized, preserved, trace⟩ :=
    key_execution_from_caller base called prk b.prk.bytes c.data.prkLayout c.data.prkFits c.data.prkSize
      c.data.prkLength typed grants rfl ready.live (through.keeps_code _ c.shaCode) (through.keeps_code _ c.keyCode)
  have retStack := retSP.trans stack
  have keep (i : Fin 7) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) = checked.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
    have slot : 2 + i.val < 12 := by have := i.isLt; omega
    have register := regs ⟨2 + i.val, slot⟩
    rw [preserved_slots i] at register
    trans called.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))
    · exact register
    · have lo := i.isLt
      have distinct (r : Nat) (bound : r < 32) (outside : r < 19 ∨ 25 < r) :
          BitVec.ofNat 5 (19 + i.val) ≠ BitVec.ofNat 5 r := by
        intro eq
        have natural := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i.val < 2 ^ 5),
          Nat.mod_eq_of_lt (by omega : r < 2 ^ 5)] at natural
        omega
      simp [called, keyArguments, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr,
        distinct 0 (by decide) (.inl (by decide)), distinct 1 (by decide) (.inl (by decide)),
        distinct 30 (by decide) (.inr (by decide)), distinct 31 (by decide) (.inr (by decide))]

  have workEq : keyWorkspace called = regionSlice b.stack 128 512 := by
    change Crypto.HMACSHA256.stackRegion called.sp 512 = _
    rw [stack, c.stack_eq, Crypto.HMACSHA256.stackRegion_slice s.sp 832 128 512 (by decide)]
    unfold Crypto.HMACSHA256.stackRegion localStack
    rw [BitVec.sub_sub]
    rfl
  have outputEq : keyOutput called = regionSlice b.stack 736 64 := by
    unfold keyOutput
    rw [output]
    exact (c.local_region 96 64).symm
  have offWork : (keyWorkspace called).Disjoint (savedFrame s) := by
    rw [workEq, c.saved_slice]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide)
      (c.stack_bytes.symm ▸ (by decide : 640 + 96 ≤ 832))
  have offOutput : (savedFrame s).Disjoint (keyOutput called) := by
    rw [outputEq, c.saved_slice]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide)
      (c.stack_bytes.symm ▸ (by decide : 736 + 64 ≤ 832))
  refine ⟨out, _, setup.1.append keyRun, ?_, ⟨retPC, retStack, live,
    ⟨(keep ⟨0, by decide⟩).trans ready.params.prk, (keep ⟨1, by decide⟩).trans ready.params.info,
      (keep ⟨2, by decide⟩).trans ready.params.scratch, (keep ⟨3, by decide⟩).trans ready.params.output,
      (keep ⟨4, by decide⟩).trans ready.params.length⟩,
    (keep ⟨6, by decide⟩).trans destination.2, ?_, ?_, ?_⟩, actual, rfl, trace⟩
  · rw [List.length_append, setup.2]
    exact Nat.add_le_add_left (key_trace_step_bound trace) _
  · simpa only [output] using normalized
  · intro p saved
    exact (preserved p (fun hit => offWork p ⟨hit, saved⟩)
      (fun hit => offOutput p ⟨saved, hit⟩)).trans (congrArg (·.cells p) ready.memory)
  · intro p outside
    have awayStack : ¬ (keyWorkspace called).Contains p := fun hit =>
      outside (c.stack_slice_inside 128 512 (by decide) p (by rw [← workEq]; exact hit))
    have awayKey : ¬ (keyOutput called).Contains p := fun hit =>
      outside (c.stack_slice_inside 736 64 (by decide) p (by rw [← outputEq]; exact hit))
    exact (preserved p awayStack awayKey).trans
      ((congrArg (·.cells p) ready.memory).trans (c.spill_frame p (fun hit => outside (c.saved_inside p hit))))

end Crypto.HKDFSHA256.ARM64
