import Proofs.BlsG2Double.X86Context
import Proofs.BlsG2Double.X86WrapperFrame

set_option autoImplicit false

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

def savedArea (s : Cpu) : Region := slice (stackRegion s) 808 48

theorem saved_area_base (s : Cpu) : (savedArea s).base = savedBase s := by
  change s.regs.get .rsp-856#64+808#64 = s.regs.get .rsp-48#64
  bv_omega

theorem saved_valid {base : Val} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 808 48 c.stackValid (by change 856 ≤ 856; decide) (by decide)

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) :
    (savedArea c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 808 48 c.stackValid (by change 856 ≤ 856; decide) (by decide) p

theorem saved_work {base : Val} (c : Invocation base) :
    (workRegion (layout c.cpu)).Disjoint (savedArea c.cpu) := by
  rw [work_slice]
  exact slices_disjoint _ 320 480 808 48 c.stackValid (by decide)
    (by change 856 ≤ 856; decide) (by decide) (by decide)

theorem saved_spill {base : Val} (c : Invocation base) :
    (layout c.cpu).spill.Disjoint (savedArea c.cpu) := by
  rw [spill_slice]
  exact slices_disjoint _ 0 320 808 48 c.stackValid (by decide)
    (by change 856 ≤ 856; decide) (by decide) (by decide)

def captured (s : Cpu) := execute capture s

theorem capture_outside {base : Val} (c : Invocation base) (p : Val) (away : ¬(savedArea c.cpu).Contains p) :
    (captured c.cpu).mem.read p = c.cpu.mem.read p := by
  rw [show (captured c.cpu).mem = pushedMemory c.cpu 6 from (capture_effect c.cpu c.live).memory]
  have beyond := caller_outside_delta _ (saved_valid c) p away
  rw [saved_area_base] at beyond
  have same := frame_saved_outside .entry c.cpu p beyond
  rwa [frame_saved_memory] at same

theorem start {base : Val} (c : Invocation base) :
    ∃ trace, LinkedReplay (family base) c.authority c.cpu trace (captured c.cpu) ∧
      trace.length = capture.length ∧ trace = wrapperEvents capture c.cpu ∧ AtWrapper c (captured c.cpu) 23 ∧
      View (layout c.cpu) (byteView (captured c.cpu).mem) (inputValue (layout c.cpu) (byteView c.cpu.mem)) (fun _ => none) := by
  obtain ⟨events,path,len,seen⟩ := capture_path c
  have initial := capture_effect c.cpu c.live
  have here : (captured c.cpu).rip = base+BitVec.ofNat 64 23 := by
    rw [show (captured c.cpu).rip = c.cpu.rip+23#64 from initial.pc,c.pc]
  have context : Context base c.cpu := ⟨c.modulusMatches, c.arithmeticModulus, c.inverseMatches⟩
  have kept : Context base (captured c.cpu) := by
    apply context.frame c
    intro op p held
    have same := capture_outside c p (fun h => c.stackArithmetic op p ⟨saved_inside c p h, held⟩)
    simp only [byteView, Arm64.Memory.ofFn, same]
  have ready : AtWrapper c (captured c.cpu) 23 :=
    ⟨⟨here, initial.pointers,
      (Placed.mk c.code).after (by rw [c.pc]; exact path) c.codeRights, initial.live.trans c.live⟩, kept⟩
  refine ⟨events,path,len,seen,ready,⟨?_,by intro i n h; cases h⟩⟩
  intro i
  apply congrArg Crypto.BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) i)
  intro p inside
  have keep := capture_outside c p (fun h => c.stackSource p
    ⟨saved_inside c p h,inputSlot_inside (layout_valid c) i p inside⟩)
  simp only [byteView, Arm64.Memory.ofFn, keep]

end Crypto.BlsG2Double.X86_64
