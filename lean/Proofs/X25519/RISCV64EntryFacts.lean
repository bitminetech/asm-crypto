import Proofs.X25519.RISCV64EntryReplay
import Proofs.X25519.LadderFunctional

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Words modulus ofLE_words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (ofLE)

theorem Invocation.pushed_frame {base : Addr} (c : Invocation base) (p : Addr)
    (outside : ¬(allocation c.cpu).Contains p) :
    (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(entered_frame c.cpu).memory]
  unfold pushed
  apply writeWords_outside
  let region := regionSlice (allocation c.cpu) 752 104
  have address : c.cpu.reg 2 - 624#64 + 512#64 = region.base := by
    unfold region regionSlice allocation Crypto.HMACSHA256.stackRegion
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [address]
  apply caller_outside_delta region (regionSlice_valid _ _ _ c.allocationValid (by change 752 + 104 ≤ 864; decide))
  exact fun hit => outside (regionSlice_inside _ _ _ c.allocationValid (by change 752 + 104 ≤ 864; decide) p hit)

theorem Invocation.entered_inputs {base : Addr} (c : Invocation base) :
    scalarWords (entered c.cpu) = scalarWords c.cpu ∧ coordinateWords (entered c.cpu) = coordinateWords c.cpu := by
  have input (addr : Addr) (valid : (⟨addr,32⟩ : Region).Valid)
      (apart : (allocation c.cpu).Disjoint ⟨addr,32⟩) :
      readWords (entered c.cpu).mem addr = readWords c.cpu.mem addr := by
    apply readWords_of_cells
    intro j hj
    exact c.pushed_frame _ (fun hit => apart _ ⟨hit, caller_region_contains_offset _ valid j hj⟩)
  unfold scalarWords coordinateWords
  rw [(entered_frame c.cpu).regs 10 (by decide), (entered_frame c.cpu).regs 11 (by decide)]
  exact ⟨input _ c.scalarValid c.scalarApart, input _ c.coordinateValid c.coordinateApart⟩

theorem Invocation.input_stack {base : Addr} (c : Invocation base) :
    (fullInput c.cpu).reg 2 = (entered c.cpu).reg 2 :=
  (inputs_initialized (entered c.cpu) c.entered_layout).2.1

theorem Invocation.input_dst {base : Addr} (c : Invocation base) :
    (fullInput c.cpu).reg 18 = c.cpu.reg 12 :=
  (inputs_initialized (entered c.cpu) c.entered_layout).2.2.1.trans ((entered_frame c.cpu).regs 12 (by decide))

theorem Invocation.loop_head {base : Addr} (c : Invocation base) :
    LoopHead base (decodeScalar (scalarWords c.cpu).bytes) 254 false (fullInput c.cpu) := by
  let s := entered c.cpu
  obtain ⟨mem, stack, _, index, old, pc⟩ := inputs_initialized s c.entered_layout
  obtain ⟨scalar, u⟩ := c.entered_inputs
  have atEntry : s.pc = base + 56#64 := (entered_frame c.cpu).pc.trans (congrArg (· + 56#64) c.pc)
  refine ⟨?_, index, old, ?_, ?_⟩
  · change (readyInput s).pc = _
    rw [pc, atEntry, BitVec.add_assoc]
    rfl
  · change (⟨(readyInput s).reg 2, 512⟩ : Region).Valid
    rw [stack]
    exact c.entered_layout.localValid
  · intro j
    change (readyInput s).mem.read64 ((readyInput s).reg 2 + _) = _
    rw [mem, stack]
    change readWords s.mem (s.reg 10) = scalarWords c.cpu at scalar
    rw [clampWords_limb, ← scalar]
    apply initial_store_value
    have hi := j.isLt
    obtain ⟨j, hi⟩ := j
    interval_cases j <;> simp [initialStores, scalarStores, wordAt, clampWords]

theorem Invocation.initialized {base : Addr} (c : Invocation base) :
    Initialized (coordinateWords c.cpu).bytes (fieldImage (fullInput c.cpu)) := by
  let s := entered c.cpu
  let u := readWords s.mem (s.reg 11)
  let key := readWords s.mem (s.reg 10)
  let t := fullInput c.cpu
  have value (slot : Slot) (w : Words)
      (listed : ∀ j : Fin 4, (slot.offset + 8 * j.val, wordAt w j) ∈ initialStores key u) :
      fieldImage t slot = w.bytes := by
    unfold fieldImage ARM64.fieldImage
    have sp : t.reg 2 = s.reg 2 := c.input_stack
    have memory : t.mem = _ := (inputs_initialized s c.entered_layout).1
    rw [sp, memory]
    exact congrArg Words.bytes (initialized_block _ _ _ _ _ _ listed)
  have cu : fieldImage t .u = (maskCoordinateWords u).bytes := by
    apply value
    rintro ⟨j, hj⟩
    interval_cases j <;> simp [initialStores, coordinateStores, Slot.offset, wordAt]
  have x2 : fieldImage t .x2 = (⟨1,0,0,0⟩ : Words).bytes := by
    apply value
    rintro ⟨j,hj⟩
    interval_cases j <;> simp [initialStores, pointStores, Slot.offset, wordAt]
  have z2 : fieldImage t .z2 = (⟨0,0,0,0⟩ : Words).bytes := by
    apply value
    rintro ⟨j,hj⟩
    interval_cases j <;> simp [initialStores, pointStores, Slot.offset, wordAt]
  have x3 : fieldImage t .x3 = (maskCoordinateWords u).bytes := by
    apply value
    rintro ⟨j,hj⟩
    interval_cases j <;> simp [initialStores, coordinateStores, Slot.offset, wordAt]
  have z3 : fieldImage t .z3 = (⟨1,0,0,0⟩ : Words).bytes := by
    apply value
    rintro ⟨j,hj⟩
    interval_cases j <;> simp [initialStores, pointStores, Slot.offset, wordAt]
  have coord : u = coordinateWords c.cpu := c.entered_inputs.2
  have masked : ofLE (maskCoordinateWords u).bytes = decodeU (coordinateWords c.cpu).bytes := by
    rw [ofLE_words, maskCoordinateWords_value, coord]
  have n0 : ofLE (⟨0, 0, 0, 0⟩ : Words).bytes % modulus = 0 := by decide +kernel
  have n1 : ofLE (⟨1, 0, 0, 0⟩ : Words).bytes % modulus = 1 := by decide +kernel
  constructor
  · change ofLE (fieldImage t .u) % modulus = _
    rw [cu, masked]
  · change project (fieldImage t).residues false = _
    unfold project LadderState.initial
    simp only [FieldImage.residues, x2, z2, x3, z3, masked, n0, n1]

end Crypto.X25519.Ladder.RISCV64
