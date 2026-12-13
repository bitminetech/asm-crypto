import Proofs.BlsFp2Inverse.X86FieldGrants

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.BlsFpMul.X86_64 (CallGrants savedBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)

def leftSlot (site : Site) : Slot := site.sources.headD (.input 0)
def rightSlot (site : Site) : Slot := (site.sources.drop 1).headD (.input 0)

theorem mul_slots (site : Site) (kind : site.operation = .multiply) :
    leftSlot site ∈ site.sources ∧ rightSlot site ∈ site.sources := by
  cases site <;> simp [Site.operation, leftSlot, rightSlot, Site.sources] at kind ⊢

structure MulPointers (site : Site) (initial entry : Cpu) : Prop where
  result : entry.regs.get .rdx = (site.destination.area (layout initial)).base
  left : entry.regs.get .rdi = ((leftSlot site).area (layout initial)).base
  right : entry.regs.get .rsi = ((rightSlot site).area (layout initial)).base
  stack : entry.regs.get .rsp = initial.regs.get .rsp - 160#64

theorem mul_pointers {site : Site} {base : Val} {initial before entry : Cpu}
    (kind : site.operation = .multiply) (registers : ChildRegisters fast site base initial before entry) :
    MulPointers site initial entry := by
  have dst := registers.dest
  have src := registers.sources
  have sp := registers.nested
  cases site <;> simp [Site.operation] at kind
  all_goals
    simp [Site.sources, leftSlot, rightSlot] at src
    exact ⟨dst, src.1, src.2, sp⟩

theorem slot_bytes (l : Layout) (slot : Slot) : (slot.area l).bytes = 48 := by
  cases slot <;> rfl

def MulGrants (fast : Bool) (authority : Authority) (base : Val) (s : Cpu) : Prop :=
  if fast then Crypto.BlsFpMul.X86_64.ADX.CallGrants authority base s
  else Crypto.BlsFpMul.X86_64.StandardCall.CallGrants authority base s

theorem multiply_grants {base : Val} (c : Invocation fast base) {s : Cpu} {site : Site}
    (kind : site.operation = .multiply) (regs : MulPointers site c.cpu s) :
    MulGrants fast c.authority (codeBase fast base .multiply) s := by
  have sources := mul_slots site kind
  have left := tracked_source site (leftSlot site) sources.1
  have right := tracked_source site (rightSlot site) sources.2
  have destination := tracked_destination site
  have valid := valid_layout c
  let spill := Crypto.BlsFpMul.X86_64.stackRegion s
  have spillValid := multiply_frame_valid (c := c) regs.stack
  have spillInside (p : Val) (inside : spill.Contains p) : (frame c.cpu).Contains p :=
    nestedFrame_inside c p (multiply_frame_inside regs.stack p inside)
  cases fast <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off width fit
    rw [regs.left]
    exact region_access _ (slot_valid valid _ left) false (read_slot c _ left) off width (by rwa [slot_bytes])
  · intro off width fit
    rw [regs.right]
    exact region_access _ (slot_valid valid _ right) false (read_slot c _ right) off width (by rwa [slot_bytes])
  · intro off width fit
    rw [regs.result]
    exact region_access _ (slot_valid valid _ destination) true (write_destination c site) off width (by rwa [slot_bytes])
  · intro off fit
    exact region_access spill spillValid false (fun p h => c.readStack p (spillInside p h)) off 8
      (by change off + 8 ≤ 64; omega)
  · intro off fit
    exact region_access spill spillValid true (fun p h => c.writeStack p (spillInside p h)) off 8
      (by change off + 8 ≤ 64; omega)
  · have link : (nestedReturn c.cpu).base = s.regs.get .rsp := by
      unfold nestedReturn frame
      rw [stackRegion_slice _ _ _ _ (by decide), regs.stack]
      rfl
    have validLink : (nestedReturn c.cpu).Valid :=
      regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide)
    have read (p : Val) (h : (nestedReturn c.cpu).Contains p) : canonical p = true ∧ c.authority.readable p :=
      c.readStack p (regionSlice_inside _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide) p h)
    have access := region_access _ validLink false read 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [link, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using access
  · intro off width lower upper
    rw [pool_offset (fast := false) _ _ lower]
    exact region_access _ c.readPool.extent false c.readPool.read _ _
      (by change off - Crypto.BlsFpMul.Standard.x86ModulusOffset + width ≤ 56; omega)

  · intro off width fit
    rw [regs.left]
    exact region_access _ (slot_valid valid _ left) false (read_slot c _ left) off width (by rwa [slot_bytes])
  · intro off width fit
    rw [regs.right]
    exact region_access _ (slot_valid valid _ right) false (read_slot c _ right) off width (by rwa [slot_bytes])
  · intro off width fit
    rw [regs.result]
    exact region_access _ (slot_valid valid _ destination) true (write_destination c site) off width (by rwa [slot_bytes])
  · intro off fit
    exact region_access spill spillValid false (fun p h => c.readStack p (spillInside p h)) off 8
      (by change off + 8 ≤ 64; omega)
  · intro off fit
    exact region_access spill spillValid true (fun p h => c.writeStack p (spillInside p h)) off 8
      (by change off + 8 ≤ 64; omega)
  · have link : (nestedReturn c.cpu).base = s.regs.get .rsp := by
      unfold nestedReturn frame
      rw [stackRegion_slice _ _ _ _ (by decide), regs.stack]
      rfl
    have validLink : (nestedReturn c.cpu).Valid :=
      regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide)
    have read (p : Val) (h : (nestedReturn c.cpu).Contains p) : canonical p = true ∧ c.authority.readable p :=
      c.readStack p (regionSlice_inside _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide) p h)
    have access := region_access _ validLink false read 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [link, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using access
  · intro off width lower upper
    rw [pool_offset (fast := true) _ _ lower]
    exact region_access _ c.readPool.extent false c.readPool.read _ _
      (by change off - Crypto.BlsFpMul.Standard.x86ADXModulusOffset + width ≤ 56; omega)

end Crypto.BlsFp2Inverse.X86_64
