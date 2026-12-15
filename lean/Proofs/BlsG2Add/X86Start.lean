import Proofs.BlsG2Add.X86Context
import Proofs.BlsG2Add.X86Capture

set_option autoImplicit false

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

def savedArea (s : Cpu) : Region := slice (stackRegion s) 2408 48

theorem saved_area_base (s : Cpu) : (savedArea s).base = savedBase s := by
  change s.regs.get .rsp-2456#64+2408#64 = s.regs.get .rsp-48#64
  bv_omega

theorem saved_valid {base : Val} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 2408 48 c.stackValid (by change 2456 ≤ 2456; decide) (by decide)

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) :
    (savedArea c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 2408 48 c.stackValid (by change 2456 ≤ 2456; decide) (by decide) p

theorem saved_work {base : Val} (c : Invocation base) :
    (workRegion (layout c.cpu)).Disjoint (savedArea c.cpu) := by
  rw [work_slice]
  exact slices_disjoint _ 1344 1056 2408 48 c.stackValid (by decide)
    (by change 2456 ≤ 2456; decide) (by decide) (by decide)

theorem saved_spill {base : Val} (c : Invocation base) :
    (layout c.cpu).spill.Disjoint (savedArea c.cpu) := by
  rw [spill_slice]
  exact slices_disjoint _ 1016 328 2408 48 c.stackValid (by decide)
    (by change 2456 ≤ 2456; decide) (by decide) (by decide)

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
      trace.length = capture.length ∧ trace = wrapperEvents capture c.cpu ∧ AtWrapper c (captured c.cpu) 26 ∧
      View (layout c.cpu) (byteView (captured c.cpu).mem) (inputValue (layout c.cpu) (byteView c.cpu.mem) false)
        (inputValue (layout c.cpu) (byteView c.cpu.mem) true) (fun _ => none) := by
  obtain ⟨events,path,len,seen⟩ := capture_path c
  have initial := capture_effect c.cpu c.live
  have here : (captured c.cpu).rip = base+BitVec.ofNat 64 26 := by
    rw [show (captured c.cpu).rip = c.cpu.rip+26#64 from initial.pc,c.pc]
  have context : Context base c.cpu := ⟨c.modulusMatches, c.arithmeticModulus, c.inverseMatches⟩
  have kept : Context base (captured c.cpu) := by
    apply context.frame c
    intro op p held
    have same := capture_outside c p (fun h => c.stackArithmetic op p ⟨saved_inside c p h, held⟩)
    simp only [byteView, Arm64.Memory.ofFn, same]
  have ready : AtWrapper c (captured c.cpu) 26 :=
    ⟨⟨here, initial.pointers,
      (Placed.mk c.code).after (by rw [c.pc]; exact path) c.codeRights, initial.live.trans c.live⟩, kept⟩
  refine ⟨events,path,len,seen,ready,⟨?_,by intro i n h; cases h⟩⟩
  intro side i
  have read : inputValue (layout c.cpu) (byteView (captured c.cpu).mem) side i =
      inputValue (layout c.cpu) (byteView c.cpu.mem) side i := by
    unfold inputValue
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) side i)
    intro p inside
    have keep := capture_outside c p (fun h => c.stackSource side p
          ⟨saved_inside c p h,inputSlot_inside (layout_valid c) side i p inside⟩)
    simp only [byteView, Arm64.Memory.ofFn, keep]
  cases side <;> exact read

end Crypto.BlsG2Add.X86_64
