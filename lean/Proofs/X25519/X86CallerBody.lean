import Proofs.X25519.X86Invocation

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside savedBase)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X25519.Invert.X86_64 (CodeState)
open Crypto.X25519.Invert.ARM64 (storeWords_eq)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (storeWords)

def enter (s : Cpu) : Cpu := execute saveFrame s

theorem Invocation.allocationValid {base : Val} (c : Invocation base) :
    (allocation c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

theorem Invocation.localBase {base : Val} (c : Invocation base) :
    (enter c.cpu).regs.get .rsp = (allocation c.cpu).base + BitVec.ofNat 64 208 := by
  have entered : (enter c.cpu).regs = c.cpu.regs.set .rsp (c.cpu.regs.get .rsp - 568#64) :=
    (entry_frame _ c.live).1
  rw [entered, Regs.get_set_same]
  change c.cpu.regs.get .rsp - 568#64 = c.cpu.regs.get .rsp - 776#64 + BitVec.ofNat 64 208
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem Invocation.slotOutside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(allocation c.cpu).Contains p) (off width : Nat) (fits : off + width ≤ 568) :
    width ≤ (p - ((enter c.cpu).regs.get .rsp + BitVec.ofNat 64 off)).toNat := by
  let slice := regionSlice (allocation c.cpu) (208 + off) width
  have bound : 208 + off + width ≤ (allocation c.cpu).bytes := by change _ ≤ 776; omega
  have no : ¬slice.Contains p :=
    fun hit => outside (regionSlice_inside _ _ _ c.allocationValid bound p hit)
  have result := caller_outside_delta slice (regionSlice_valid _ _ _ c.allocationValid bound) p no
  have location : slice.base = (enter c.cpu).regs.get .rsp + BitVec.ofNat 64 off := by
    unfold slice regionSlice
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← c.localBase]
  simpa only [location] using result

theorem Invocation.inputEntry {base : Val} (c : Invocation base) : InputEntry (enter c.cpu) := by
  have regs : (enter c.cpu).regs = c.cpu.regs.set .rsp (c.cpu.regs.get .rsp - 568#64) :=
    (entry_frame _ c.live).1
  have data (r : GPR) (away : .rsp ≠ r) : (enter c.cpu).regs.get r = c.cpu.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ away]
  have offScalar (n : Nat) (valid : n < 32) : ¬(allocation c.cpu).Contains
      (c.cpu.regs.get .rdi + BitVec.ofNat 64 n) :=
    fun h => c.scalarApart _ ⟨h, caller_region_contains_offset _ c.scalarValid n valid⟩
  have offCoordinate (n : Nat) (valid : n < 32) : ¬(allocation c.cpu).Contains
      (c.cpu.regs.get .rsi + BitVec.ofNat 64 n) :=
    fun h => c.coordinateApart _ ⟨h, caller_region_contains_offset _ c.coordinateValid n valid⟩
  apply input_entry _ (entry_frame _ c.live).2.2.2
  · intro i j k
    rw [show (execute saveFrame c.cpu).regs.get .rdi = _ from data .rdi (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.slotOutside _ (offScalar _ (by have := i.isLt; have := k.isLt; omega)) _ _
      (by have := j.isLt; omega)
  · intro i j k
    rw [show (execute saveFrame c.cpu).regs.get .rsi = _ from data .rsi (by decide)]
    have apart := offCoordinate (8 * i.val + k.val) (by have := i.isLt; have := k.isLt; omega)
    exact ⟨c.slotOutside _ apart _ _ (by have := j.isLt; omega),
      c.slotOutside _ apart _ _ (by have := j.isLt; omega)⟩
  · intro j hj
    rw [show (execute saveFrame c.cpu).regs.get .rsi = _ from data .rsi (by decide)]
    have out := c.slotOutside _ (offCoordinate j hj) 0 32 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using out

attribute [local irreducible] storeWords
private theorem wrote_outside (m : Arm64.Memory) (sp p : Val) (w : Words) (away : 32 ≤ (p - sp).toNat) :
    (storeWords m sp w).cells p = m.cells p := by
  rw [storeWords_eq]
  exact writeWords_outside _ _ _ _ _ away

set_option maxRecDepth 8192 in
private theorem initial_cells (m : Arm64.Memory) (sp p : Val) (scalar u : Words)
    (away : ∀ off : Nat, off + 32 ≤ 512 → 32 ≤ (p - (sp + BitVec.ofNat 64 off)).toNat) :
    (ARM64.initialFieldMemory (storeWords m sp scalar) sp u).cells p = m.cells p := by
  let base := storeWords m sp scalar
  let coord := maskCoordinateWords u
  let one : Words := ⟨1, 0, 0, 0⟩
  let zero : Words := ⟨0, 0, 0, 0⟩
  let a := storeWords base (sp + BitVec.ofNat 64 32) coord
  let b := storeWords a (sp + BitVec.ofNat 64 128) coord
  let c := storeWords b (sp + BitVec.ofNat 64 160) one
  let d := storeWords c (sp + BitVec.ofNat 64 64) one
  let e := storeWords d (sp + BitVec.ofNat 64 96) zero
  change e.cells p = m.cells p
  calc
    e.cells p = d.cells p := wrote_outside d _ p zero (away 96 (by decide))
    _ = c.cells p := wrote_outside c _ p one (away 64 (by decide))
    _ = b.cells p := wrote_outside b _ p one (away 160 (by decide))
    _ = a.cells p := wrote_outside a _ p coord (away 128 (by decide))
    _ = base.cells p := wrote_outside base _ p coord (away 32 (by decide))
    _ = m.cells p := wrote_outside m _ p scalar (by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using away 0 (by decide))

set_option maxRecDepth 8192 in
theorem InputEntry.keeps_outside {s : Cpu} (input : InputEntry s) (p : Val)
    (away : ∀ off : Nat, off + 32 ≤ 512 → 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 off)).toNat) :
    (afterInput s).mem.read p = s.mem.read p := by
  have written := initial_cells (byteView s.mem) (s.regs.get .rsp) p
    (clampWords (scalarWords s)) (coordinateWords s) away
  rw [← byteView_read, ← byteView_read]
  apply read8_of_cell p
  rw [input.memory]
  exact written

theorem Invocation.entryOutside {base : Val} (c : Invocation base) (p : Val)
    (out : ¬(allocation c.cpu).Contains p) :
    (afterInput (enter c.cpu)).mem.read p = c.cpu.mem.read p := by
  have first := c.inputEntry.keeps_outside p (fun off fit =>
    c.slotOutside p out off 32 (by omega))
  have saved : 48 ≤ (p - savedBase c.cpu).toNat := by
    have gap := c.slotOutside p out 520 48 (by decide)
    have start : (enter c.cpu).regs.get .rsp + BitVec.ofNat 64 520 = savedBase c.cpu := by
      rw [c.localBase, savedBase, BitVec.add_assoc]
      change c.cpu.regs.get .rsp - 776#64 + BitVec.ofNat 64 728 = c.cpu.regs.get .rsp - 48#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rwa [start] at gap
  have initial := frame_saved_outside .entry c.cpu p saved
  rw [frame_saved_memory] at initial
  have mem : (enter c.cpu).mem = pushedMemory c.cpu 6 := (entry_frame _ c.live).2.1
  rw [mem] at first
  exact first.trans initial

theorem Invocation.inverseArea {base : Val} (c : Invocation base) :
    InverseArea c.authority ((enter c.cpu).regs.get .rsp) := by
  let sp := (enter c.cpu).regs.get .rsp
  have coords : sp = c.cpu.regs.get .rsp - 568#64 := by
    have regs := (entry_frame c.cpu c.live).1
    change (enter c.cpu).regs = _ at regs
    rw [show sp = (enter c.cpu).regs.get .rsp from rfl, regs, Regs.get_set_same]
  have align : sp.toNat + 568 = (c.cpu.regs.get .rsp).toNat := by
    rw [coords]
    exact frame_base_end _ 568 (by have := c.stackRoom; omega)
  have start : sp - 208#64 = (allocation c.cpu).base := by
    rw [coords, BitVec.sub_sub]
    rfl
  have slice : Crypto.X25519.Ladder.X86_64.inverseArea sp = regionSlice (allocation c.cpu) 0 720 := by
    unfold Crypto.X25519.Ladder.X86_64.inverseArea regionSlice
    rw [start]
    simp
  change InverseArea c.authority sp
  refine ⟨by have := c.stackRoom; omega, by have := c.stackAlignment; omega, ?_, ?_⟩
  · rw [slice]
    exact regionSlice_valid _ _ _ c.allocationValid (by change 720 ≤ 776; decide)
  · intro p h
    rw [slice] at h
    exact c.stackRights p (regionSlice_inside _ _ _ c.allocationValid (by change 720 ≤ 776; decide) p h)

theorem call_stack_grant {a : Authority} {sp : Val} (full : InverseArea a sp) :
    StackGrants a sp := by
  have begin : (inverseArea sp).base + BitVec.ofNat 64 128 = sp - 80#64 := by
    unfold inverseArea
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have locals : regionSlice (inverseArea sp) 208 512 = (⟨sp, 512⟩ : Region) := by
    unfold regionSlice inverseArea
    change (⟨sp - 208#64 + 208#64, 512⟩ : Region) = _
    rw [BitVec.sub_add_cancel]
  have area : regionSlice (inverseArea sp) 128 592 = callStackArea sp := by
    unfold regionSlice callStackArea
    rw [begin]
  refine ⟨by have := full.floor; omega, ?_, ?_⟩
  · rw [← locals]
    exact regionSlice_valid _ _ _ full.valid (by change 720 ≤ 720; decide)
  · intro p inside
    rw [← area] at inside
    exact full.both p (regionSlice_inside _ _ _ full.valid (by change 720 ≤ 720; decide) p inside)

theorem Invocation.inputReady {base : Val} (c : Invocation base) :
    WorkReady base c.authority (afterInput (enter c.cpu)) := by
  have carry {address : Val} {bytes : List (Array UInt8)}
      (before : loaded bytes address c.cpu) (rights : CodeAuthority bytes address c.authority) :
      loaded bytes address (afterInput (enter c.cpu)) := by
    intro j hi
    let p := address + BitVec.ofNat 64 j
    have off : ¬(allocation c.cpu).Contains p := fun hit =>
      rights.separate p (rights.code j hi).2 (c.stackRights p hit).2.2
    exact (congrArg UInt8.ofBitVec (c.entryOutside p off)).trans (before j hi)
  have h := c.inputEntry
  refine ⟨⟨carry c.images.top c.images.topRights, c.images.topRights,
    fun job => carry (c.images.bodies job) (c.images.bodyRights job), c.images.bodyRights,
    carry c.images.swap c.images.swapRights, c.images.swapRights⟩, ?_, h.live⟩
  rw [h.stack]
  exact call_stack_grant c.inverseArea

theorem Invocation.inputInverse {base : Val} (c : Invocation base) :
    CodeState (inverseBase base) (afterInput (enter c.cpu)) :=
  inverse_images_of_readonly
    (fun p nonwritable => c.entryOutside p (fun hit => nonwritable (c.stackRights p hit).2.2))
    c.inverseCode c.inverseRights c.tableRights


end Crypto.X25519.Ladder.X86_64
