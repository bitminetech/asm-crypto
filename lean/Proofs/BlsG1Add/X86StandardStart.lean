import Proofs.BlsG1Add.X86StandardPlanRun
import Proofs.BlsG1Add.X86StandardWrapperFrame

set_option autoImplicit false

namespace Crypto.BlsG1Add.Standard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Mul (read_field_agree)

def savedArea (s : Cpu) : Region := slice (stackRegion s) 1336 48

theorem saved_area_base (s : Cpu) : (savedArea s).base = savedBase s := by
  change s.regs.get .rsp-1384#64+1336#64 = s.regs.get .rsp-48#64
  bv_omega

theorem saved_valid {base : Val} (c : Invocation base) : (savedArea c.cpu).Valid :=
  slice_valid _ 1336 48 c.stackValid (by change 1384 ≤ 1384; decide) (by decide)

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) :
    (savedArea c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 1336 48 c.stackValid (by change 1384 ≤ 1384; decide) (by decide) p

theorem saved_work {base : Val} (c : Invocation base) :
    (workRegion (layout c.cpu)).Disjoint (savedArea c.cpu) := by
  rw [work_slice]
  exact slices_disjoint _ 608 720 1336 48 c.stackValid (by decide)
    (by change 1384 ≤ 1384; decide) (by decide) (by decide)

theorem saved_spill {base : Val} (c : Invocation base) :
    (layout c.cpu).spill.Disjoint (savedArea c.cpu) := by
  rw [spill_slice]
  exact slices_disjoint _ 544 64 1336 48 c.stackValid (by decide)
    (by change 1384 ≤ 1384; decide) (by decide) (by decide)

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
  have ready : AtWrapper c (captured c.cpu) 26 :=
    ⟨⟨here,initial.pointers,(Placed.mk c.code).after path c.codeRights,initial.live.trans c.live⟩,
      pool_kept c path (initial_pool c)⟩
  have value (side : Bool) (i : Fin 3) :
      inputValue (layout c.cpu) (byteView (captured c.cpu).mem) side i =
        inputValue (layout c.cpu) (byteView c.cpu.mem) side i := by
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ (inputSlot_valid (layout_valid c) side i)
    intro p inside
    have keep := capture_outside c p (fun h => c.stackSource side p
      ⟨saved_inside c p h,inputSlot_inside (layout_valid c) side i p inside⟩)
    simp only [byteView, Arm64.Memory.ofFn, keep]
  exact ⟨events,path,len,seen,ready,⟨value false,value true,by intro i n h; cases h⟩⟩

end Crypto.BlsG1Add.Standard.X86_64
