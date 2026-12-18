import Proofs.BlsSimpleSwu.X86Entered
import Proofs.BlsSimpleSwu.X86Capture
import Proofs.BlsSimpleSwu.Layout
import Proofs.BlsSimpleSwu.Plan

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256 (stackRegion_slice stackRegion_valid regionSlice_subset)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def frame (s : Cpu) : Region := Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 2360
def output (s : Cpu) : Region := ⟨s.regs.get .rdi, 192⟩
def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def workingStack (s : Cpu) := s.regs.get .rsp - 936#64
def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rsi, s.rip + BitVec.ofNat 64 x86TableDelta, workingStack s, regionSlice (frame s) 0 1424⟩

def saveArea (s : Cpu) := regionSlice (frame s) 2312 48
def linkArea (s : Cpu) := regionSlice (frame s) 1416 8

theorem work_region (s : Cpu) : (layout s).workArea = regionSlice (frame s) 1424 880 := by
  rw [frame, stackRegion_slice _ _ _ _ (by decide +kernel)]
  rfl

theorem link_region (s : Cpu) : linkArea s = ⟨workingStack s - 8#64, 8⟩ := by
  rw [linkArea, frame, stackRegion_slice _ _ _ _ (by decide +kernel), workingStack, BitVec.sub_sub]
  rfl

theorem save_region (s : Cpu) : saveArea s = ⟨s.regs.get .rsp - 48#64, 48⟩ := by
  rw [saveArea, frame, stackRegion_slice _ _ _ _ (by decide +kernel)]

structure Geometry (s : Cpu) : Prop where
  stackAvailable : 2360 ≤ (s.regs.get .rsp).toNat
  input : (layout s).inputArea.Valid
  table : (layout s).tableArea.Valid
  outsideInput : (frame s).Disjoint (layout s).inputArea
  outsideTable : (frame s).Disjoint (layout s).tableArea
  outsideOutput : (frame s).Disjoint (output s)

theorem Geometry.valid (g : Geometry s) : (frame s).Valid :=
  stackRegion_valid _ _ g.stackAvailable

theorem Geometry.work (g : Geometry s) {p : Val} (hit : (layout s).workArea.Contains p) : (frame s).Contains p := by
  rw [work_region] at hit
  exact regionSlice_inside _ _ _ g.valid (by change _ ≤ 2360; decide) _ hit

theorem Geometry.child (g : Geometry s) {p : Val} (hit : (layout s).child.Contains p) : (frame s).Contains p :=
  regionSlice_inside _ 0 1424 g.valid (by change _ ≤ 2360; decide) _ hit

theorem Geometry.layout_valid (g : Geometry s) : (layout s).Valid := by
  refine ⟨g.input, g.table, ?_, fun p h => g.outsideInput p ⟨g.work h.1,h.2⟩,
    fun p h => g.outsideTable p ⟨g.work h.1,h.2⟩,
    fun p h => g.outsideInput p ⟨g.child h.1,h.2⟩,
    fun p h => g.outsideTable p ⟨g.child h.1,h.2⟩, ?_⟩
  · rw [work_region]
    exact regionSlice_valid _ _ _ g.valid (by change _ ≤ 2360; decide)
  · rw [work_region]
    exact regionSlices_disjoint _ 0 1424 1424 880 g.valid (by decide +kernel) (by change _ ≤ 2360; decide)

theorem Geometry.saved_child (g : Geometry s) : (layout s).child.Disjoint (saveArea s) :=
  regionSlices_disjoint _ 0 1424 2312 48 g.valid (by decide +kernel) (by change _ ≤ 2360; decide)

theorem Geometry.saved_work (g : Geometry s) : (layout s).workArea.Disjoint (saveArea s) := by
  rw [work_region]
  exact regionSlices_disjoint _ 1424 880 2312 48 g.valid (by decide +kernel) (by change _ ≤ 2360; decide)

theorem Geometry.link_away (g : Geometry s) {p : Val} (outside : ¬(layout s).child.Contains p) :
    8 ≤ (p - (workingStack s - 8#64)).toNat := by
  have valid : (linkArea s).Valid := regionSlice_valid _ 1416 8 g.valid (by change _ ≤ 2360; decide)
  have miss : ¬(linkArea s).Contains p := by
    intro hit
    apply outside
    change (regionSlice (frame s) 0 1424).Contains p
    exact regionSlice_subset _ 1416 8 0 1424 g.valid (by decide +kernel) (by decide +kernel) (by change _ ≤ 2360; decide) p hit
  rw [link_region] at valid miss
  exact Crypto.ARM64.Imported.caller_outside_delta _ valid p miss

structure Cursor (base : Val) (origin current : Cpu) (offset : Nat) : Prop where
  pc : current.rip = base + BitVec.ofNat 64 offset
  live : current.ms = none
  stack : current.regs.get .rsp = workingStack origin
  outputPointer : current.regs.get .rbx = (output origin).base
  inputPointer : current.regs.get .rbp = (layout origin).input
  table : current.regs.get .r12 = (layout origin).table

structure LocalState (base : Val) (origin current : Cpu) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  saved : ∀ p, (saveArea origin).Contains p → current.mem.read p = (execute capture origin).mem.read p
  frame : ∀ p, ¬(frame origin).Contains p → current.mem.read p = origin.mem.read p

#print axioms work_region
#print axioms link_region
#print axioms save_region
#print axioms Geometry.valid
#print axioms Geometry.work
#print axioms Geometry.child
#print axioms Geometry.layout_valid
#print axioms Geometry.saved_child
#print axioms Geometry.saved_work
#print axioms Geometry.link_away

end Crypto.BlsSimpleSwu.X86_64
