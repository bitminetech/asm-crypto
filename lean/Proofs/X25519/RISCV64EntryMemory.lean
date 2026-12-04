import Proofs.X25519.RISCV64Entry
import Proofs.X25519.RISCV64Loop
import Proofs.RISCV64.SavedFrame

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside write64_byte caller_outside_delta caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (translated_difference readWords_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X25519.Invert.RISCV64 (Op)

private theorem fin1 : (1 : Fin 4).val = 1 := rfl
private theorem fin2 : (2 : Fin 4).val = 2 := rfl
private theorem fin3 : (3 : Fin 4).val = 3 := rfl

def wordStores (sp : Addr) (m : Arm64.Memory) (pairs : List (Nat × Addr)) : Arm64.Memory :=
  pairs.foldl (fun acc (off, value) => acc.write64 (sp + BitVec.ofNat 64 off) value) m

theorem wordStores_outside (sp p : Addr) (m : Arm64.Memory) (pairs : List (Nat × Addr))
    (outside : ∀ store ∈ pairs, 8 ≤ (p - (sp + BitVec.ofNat 64 store.1)).toNat) :
    (wordStores sp m pairs).cells p = m.cells p := by
  induction pairs generalizing m with
  | nil => rfl
  | cons head tail ih =>
    exact (ih _ (fun store mem => outside _ (List.mem_cons_of_mem _ mem))).trans
      (write64_cells_outside _ _ _ _ (outside _ List.mem_cons_self))

theorem write_word_self (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  unfold Arm64.Memory.read64
  have digit (i : Fin 8) := write64_byte m p v i
  rw [digit ⟨0, by decide⟩, digit ⟨1, by decide⟩, digit ⟨2, by decide⟩, digit ⟨3, by decide⟩,
    digit ⟨4, by decide⟩, digit ⟨5, by decide⟩, digit ⟨6, by decide⟩, digit ⟨7, by decide⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := { decide := true })

theorem wordStores_current (sp : Addr) (m : Arm64.Memory) (pairs : List (Nat × Addr)) (off : Nat)
    (value : Addr) (present : (off, value) ∈ pairs)
    (unique : ∀ item ∈ pairs, item = (off, value) ∨
      ∀ j : Fin 8, 8 ≤ (BitVec.ofNat 64 off + BitVec.ofNat 64 j.val - BitVec.ofNat 64 item.1).toNat) :
    (wordStores sp m pairs).read64 (sp + BitVec.ofNat 64 off) = value := by
  let p := sp + BitVec.ofNat 64 off
  suffices result : (off, value) ∈ pairs ∨ m.read64 p = value → (wordStores sp m pairs).read64 p = value by
    exact result (.inl present)
  clear present
  induction pairs generalizing m with
  | nil => simp [wordStores]
  | cons item tail ih =>
    intro found
    have rest (store : Nat × Addr) (yes : store ∈ tail) := unique store (List.mem_cons_of_mem _ yes)
    apply ih _ rest
    rcases unique item List.mem_cons_self with rfl | disjoint
    · exact .inr (write_word_self _ _ _)
    · have stable : (m.write64 (sp + BitVec.ofNat 64 item.1) item.2).read64 p = m.read64 p := by
        apply read64_eq_of_cells
        intro j
        apply write64_cells_outside
        unfold p
        rw [BitVec.add_assoc, translated_difference]
        exact disjoint j
      rw [stable]
      rcases found with selected | ready
      · rcases List.mem_cons.mp selected with same | h
        · subst item
          have impossible := disjoint ⟨0, by decide⟩
          simp at impossible
        · exact .inl h
      · exact .inr ready

def scalarStores (raw : Words) : List (Nat × Addr) :=
  let w := clampWords raw
  [(0, w.low), (8, w.midLow), (16, w.midHigh), (24, w.high)]

def coordinateStores (raw : Words) : List (Nat × Addr) :=
  let w := maskCoordinateWords raw
  [(32,w.low), (128,w.low), (40,w.midLow), (136,w.midLow),
    (48,w.midHigh), (144,w.midHigh), (56,w.high), (152,w.high)]

def pointStores : List (Nat × Addr) :=
  [(160,1), (168,0), (176,0), (184,0), (64,1), (72,0), (80,0), (88,0),
    (96,0), (104,0), (112,0), (120,0)]

def inputSetup : List Op := scalarCopy ++ coordinateCopy ++ pointSetup

def readyInput (s : CPU) : CPU := run inputSetup s

structure CopyLayout (s : CPU) : Prop where
  localValid : (⟨s.reg 2, 512⟩ : Region).Valid
  scalarValid : (⟨s.reg 10, 32⟩ : Region).Valid
  coordinateValid : (⟨s.reg 11, 32⟩ : Region).Valid
  scalarApart : (⟨s.reg 2, 512⟩ : Region).Disjoint ⟨s.reg 10, 32⟩
  coordinateApart : (⟨s.reg 2, 512⟩ : Region).Disjoint ⟨s.reg 11, 32⟩

theorem read_from_disjoint_store {sp addr : Addr} (m : Arm64.Memory)
    (stack : (⟨sp, 512⟩ : Region).Valid) (source : (⟨addr, 32⟩ : Region).Valid)
    (apart : (⟨sp, 512⟩ : Region).Disjoint ⟨addr, 32⟩)
    (off : Nat) (fit : off + 8 ≤ 512) (i : Fin 4) (value : Addr) :
    (m.write64 (sp + BitVec.ofNat 64 off) value).read64 (addr + BitVec.ofNat 64 (8 * i.val)) =
      m.read64 (addr + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  apply write64_cells_outside
  let whole : Region := ⟨sp, 512⟩
  let store := regionSlice whole off 8
  have valid := regionSlice_valid whole off 8 stack fit
  apply caller_outside_delta store valid
  intro hit
  have onStack := regionSlice_inside whole off 8 stack fit _ hit
  have below : 8 * i.val + j.val < 32 := by have := i.isLt; have := j.isLt; omega
  have onInput := caller_region_contains_offset _ source _ below
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at onInput
  exact apart _ ⟨onStack, onInput⟩

theorem run_append (front back : List Op) (s : CPU) :
    run (front ++ back) s = run back (run front s) :=
  List.foldl_append ..

private theorem set_destination (s : CPU) :
    setDestination.step s = (s.advance 2).put 18 (s.reg 12) := by
  change (s.advance 2).put 18 (s.reg 0 + s.reg 12) = _
  rw [show s.reg 0 = 0#64 from rfl, BitVec.zero_add]

theorem scalar_copied (s : CPU) (layout : CopyLayout s) :
    let out := run scalarCopy s
    out.mem = wordStores (s.reg 2) s.mem (scalarStores (readWords s.mem (s.reg 10))) ∧
      out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 ∧ out.reg 11 = s.reg 11 ∧ out.reg 18 = s.reg 12 ∧ out.pc = s.pc + 44#64 := by
  let e := setDestination.step s
  let a := run (scalarStage 0) e
  let b := run (scalarStage 1) a
  let c := run (scalarStage 2) b
  let d := run (scalarStage 3) c
  obtain ⟨am, ap, ax, ay, az, atA⟩ := scalar_stage e 0
  obtain ⟨bm, bp, bx, byY, bz, atB⟩ := scalar_stage a 1
  obtain ⟨cm, cp, cx, cy, cz, atC⟩ := scalar_stage b 2
  obtain ⟨dm, dp, dx, dy, dz, atD⟩ := scalar_stage c 3
  have em : e.mem = s.mem := by rw [show e = _ from set_destination s]; rfl
  have er (r : Reg) (neq : r ≠ 18) : e.reg r = s.reg r := by
    rw [show e = _ from set_destination s, Crypto.RISCV64.reg_put, if_neg neq, Crypto.RISCV64.reg_advance]
    split
    · next h => subst r; rfl
    · rfl
  have ed : e.reg 18 = s.reg 12 := by
    rw [show e = _ from set_destination s]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have ep : e.pc = s.pc + 2 := by rw [show e = _ from set_destination s]; rfl
  have noRead (m : Arm64.Memory) (off : Nat) (fit : off + 8 ≤ 512) (i : Fin 4) (v : Addr) :=
    read_from_disjoint_store m layout.localValid layout.scalarValid layout.scalarApart off fit i v
  rw [copy_stages.1]
  simp only [run_append]
  change d.mem = _ ∧ d.reg 2 = _ ∧ d.reg 10 = _ ∧ d.reg 11 = _ ∧ d.reg 18 = _ ∧ d.pc = _
  refine ⟨?_, dp.trans (cp.trans (bp.trans (ap.trans (er _ (by decide))))),
    dx.trans (cx.trans (bx.trans (ax.trans (er _ (by decide))))),
    dy.trans (cy.trans (byY.trans (ay.trans (er _ (by decide))))),
    dz.trans (cz.trans (bz.trans (az.trans ed))), ?_⟩
  · rw [show d.mem = _ from dm, show c.reg 2 = _ from cp, show c.reg 10 = _ from cx,
      show c.mem = _ from cm, show b.reg 2 = _ from bp, show b.reg 10 = _ from bx,
      show b.mem = _ from bm, show a.reg 2 = _ from ap, show a.reg 10 = _ from ax,
      show a.mem = _ from am, er 2 (by decide), er 10 (by decide), em]
    have keep0 (m : Arm64.Memory) := noRead m 0 (by decide)
    have keep8 (m : Arm64.Memory) := noRead m 8 (by decide)
    have keep16 (m : Arm64.Memory) := noRead m 16 (by decide)
    simp (config := {decide := true}) only [wordStores, scalarStores, clampWords, readWords,
      wordTransform, Fin.val_zero, fin1, fin2, fin3, Nat.reduceMul,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero, if_pos, if_neg, List.foldl_cons, List.foldl_nil]
    have w01 (m : Arm64.Memory) := keep0 m 1
    have w02 (m : Arm64.Memory) := keep0 m 2
    have w03 (m : Arm64.Memory) := keep0 m 3
    have w82 (m : Arm64.Memory) := keep8 m 2
    have w83 (m : Arm64.Memory) := keep8 m 3
    have w163 (m : Arm64.Memory) := keep16 m 3
    simp only [fin1, fin2, fin3, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      at w01 w02 w03 w82 w83 w163
    simp only [w01, w02, w03, w82, w83, w163] <;> rfl
  · rw [show d.pc = _ from atD, show c.pc = _ from atC, show b.pc = _ from atB,
      show a.pc = _ from atA, ep]
    simp only [BitVec.add_assoc]
    rfl

theorem coordinate_copied (s : CPU) (layout : CopyLayout s) :
    let out := run coordinateCopy s
    out.mem = wordStores (s.reg 2) s.mem (coordinateStores (readWords s.mem (s.reg 11))) ∧
      out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 18 ∧ out.pc = s.pc + 38#64 := by
  let a := run (coordinateStage 0) s
  let b := run (coordinateStage 1) a
  let c := run (coordinateStage 2) b
  let d := run (coordinateStage 3) c
  obtain ⟨am, ap, ax, az, atA⟩ := coordinate_stage s 0
  obtain ⟨bm, bp, bx, bz, atB⟩ := coordinate_stage a 1
  obtain ⟨cm, cp, cx, cz, atC⟩ := coordinate_stage b 2
  obtain ⟨dm, dp, _, dz, atD⟩ := coordinate_stage c 3
  have noRead (m : Arm64.Memory) (off : Nat) (fit : off + 8 ≤ 512) (i : Fin 4) (v : Addr) :=
    read_from_disjoint_store m layout.localValid layout.coordinateValid layout.coordinateApart off fit i v
  rw [copy_stages.2]
  simp only [run_append]
  change d.mem = _ ∧ d.reg 2 = _ ∧ d.reg 18 = _ ∧ d.pc = _
  refine ⟨?_, dp.trans (cp.trans (bp.trans ap)), dz.trans (cz.trans (bz.trans az)), ?_⟩
  · rw [show d.mem = _ from dm, show c.reg 2 = _ from cp, show c.reg 11 = _ from cx,
      show c.mem = _ from cm, show b.reg 2 = _ from bp, show b.reg 11 = _ from bx,
      show b.mem = _ from bm, show a.reg 2 = _ from ap, show a.reg 11 = _ from ax,
      show a.mem = _ from am]
    have read32 (m : Arm64.Memory) := noRead m 32 (by decide)
    have read128 (m : Arm64.Memory) := noRead m 128 (by decide)
    have read40 (m : Arm64.Memory) := noRead m 40 (by decide)
    have read136 (m : Arm64.Memory) := noRead m 136 (by decide)
    have read48 (m : Arm64.Memory) := noRead m 48 (by decide)
    have read144 (m : Arm64.Memory) := noRead m 144 (by decide)
    simp (config := {decide := true}) only [wordStores, coordinateStores, maskCoordinateWords, readWords,
      Fin.val_zero, fin1, fin2, fin3, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero, if_pos, if_neg, List.foldl_cons, List.foldl_nil]
    have w1281 (m : Arm64.Memory) := read128 m 1
    have w321 (m : Arm64.Memory) := read32 m 1
    have w1362 (m : Arm64.Memory) := read136 m 2
    have w402 (m : Arm64.Memory) := read40 m 2
    have w1282 (m : Arm64.Memory) := read128 m 2
    have w322 (m : Arm64.Memory) := read32 m 2
    have w1443 (m : Arm64.Memory) := read144 m 3
    have w483 (m : Arm64.Memory) := read48 m 3
    have w1363 (m : Arm64.Memory) := read136 m 3
    have w403 (m : Arm64.Memory) := read40 m 3
    have w1283 (m : Arm64.Memory) := read128 m 3
    have w323 (m : Arm64.Memory) := read32 m 3
    simp only [fin1, fin2, fin3, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      at w1281 w321 w1362 w402 w1282 w322 w1443 w483 w1363 w403 w1283 w323
    simp only [w1281, w321, w1362, w402, w1282, w322, w1443, w483, w1363, w403, w1283, w323]
  · rw [show d.pc = _ from atD, show c.pc = _ from atC, show b.pc = _ from atB, show a.pc = _ from atA]
    simp only [BitVec.add_assoc]
    rfl

def initialStores (k u : Words) : List (Nat × Addr) := scalarStores k ++ coordinateStores u ++ pointStores

theorem initial_store_offsets (k u : Words) :
    (initialStores k u).map Prod.fst =
      [0,8,16,24,32,128,40,136,48,144,56,152,160,168,176,184,64,72,80,88,96,104,112,120] := rfl

private theorem same_slot_of_nodup {pairs : List (Nat × Addr)} (distinct : (pairs.map Prod.fst).Nodup)
    {a b : Nat × Addr} (ha : a ∈ pairs) (hb : b ∈ pairs) (same : a.1 = b.1) : a = b := by
  induction pairs with
  | nil => cases ha
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp ha with ha | ha
    · rcases List.mem_cons.mp hb with hb | hb
      · exact ha.trans hb.symm
      · exact False.elim (distinct.1 ((congrArg Prod.fst ha).symm ▸ (same ▸ List.mem_map_of_mem hb)))
    · rcases List.mem_cons.mp hb with hb | hb
      · exact False.elim (distinct.1 ((congrArg Prod.fst hb).symm ▸ (same.symm ▸ List.mem_map_of_mem ha)))
      · exact ih distinct.2 ha hb

theorem initial_store_value (sp : Addr) (m : Arm64.Memory) (k u : Words) (off : Nat) (value : Addr)
    (present : (off, value) ∈ initialStores k u) :
    (wordStores sp m (initialStores k u)).read64 (sp + BitVec.ofNat 64 off) = value := by
  have unique : ((initialStores k u).map Prod.fst).Nodup := by rw [initial_store_offsets]; decide +kernel
  have geometry (item : Nat × Addr) (hit : item ∈ initialStores k u) :
      item.1 % 8 = 0 ∧ item.1 < 192 := by
    have listed : item.1 ∈ (initialStores k u).map Prod.fst := List.mem_map_of_mem hit
    rw [initial_store_offsets] at listed
    exact (show ∀ x ∈ [0,8,16,24,32,128,40,136,48,144,56,152,160,168,176,184,64,72,80,88,96,104,112,120],
      x % 8 = 0 ∧ x < 192 by decide +kernel) _ listed
  apply wordStores_current _ _ _ _ _ present
  intro item hit
  by_cases eq : item.1 = off
  · exact .inl (same_slot_of_nodup unique hit present eq)
  · right
    intro j
    obtain ⟨a, afit⟩ := geometry item hit
    obtain ⟨b, bfit⟩ := geometry (off, value) present
    have k := j.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change 8 ≤ (2^64 - item.1 % 2^64 + (off % 2^64 + j.val % 2^64) % 2^64) % 2^64
    rw [Nat.mod_eq_of_lt (by omega : item.1 < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : j.val < 2^64), Nat.mod_eq_of_lt (by omega : off + j.val < 2^64)]
    by_cases before : item.1 < off
    · have normalize : 2^64 - item.1 + (off + j.val) = 2^64 + (off + j.val - item.1) := by omega
      rw [normalize, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : off + j.val - item.1 < 2^64)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2^64 - item.1 + (off + j.val) < 2^64)]
      omega

private theorem wordStores_append (sp : Addr) (m : Arm64.Memory) (a b : List (Nat × Addr)) :
    wordStores sp m (a ++ b) = wordStores sp (wordStores sp m a) b := by
  unfold wordStores
  rw [List.foldl_append]

private theorem scalar_preserves_coordinate (s : CPU) (layout : CopyLayout s) :
    readWords (run scalarCopy s).mem (s.reg 11) = readWords s.mem (s.reg 11) := by
  rw [(scalar_copied s layout).1]
  apply readWords_of_cells
  intro j hj
  apply wordStores_outside
  intro item found
  have small : item.1 + 8 ≤ 512 := by
    simp only [scalarStores, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl <;> simp
  let whole : Region := ⟨s.reg 2, 512⟩
  let written := regionSlice whole item.1 8
  apply caller_outside_delta written (regionSlice_valid whole item.1 8 layout.localValid small)
  intro encounter
  exact layout.coordinateApart _ ⟨regionSlice_inside whole item.1 8 layout.localValid small _ encounter,
    caller_region_contains_offset _ layout.coordinateValid j hj⟩

theorem inputs_initialized (s : CPU) (layout : CopyLayout s) :
    let t := readyInput s
    t.mem = wordStores (s.reg 2) s.mem (initialStores (readWords s.mem (s.reg 10)) (readWords s.mem (s.reg 11))) ∧
      t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 12 ∧ t.reg 19 = 254#64 ∧ t.reg 20 = 0#64 ∧ t.pc = s.pc + 114#64 := by
  let a := run scalarCopy s
  let b := run coordinateCopy a
  have aLayout : CopyLayout a := by
    obtain ⟨_, stack, key, coord, _, _⟩ := scalar_copied s layout
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show a.reg 2 = _ from stack]; exact layout.localValid
    · rw [show a.reg 10 = _ from key]; exact layout.scalarValid
    · rw [show a.reg 11 = _ from coord]; exact layout.coordinateValid
    · rw [show a.reg 2 = _ from stack, show a.reg 10 = _ from key]; exact layout.scalarApart
    · rw [show a.reg 2 = _ from stack, show a.reg 11 = _ from coord]; exact layout.coordinateApart
  obtain ⟨am, ap, _, au, ad, aPC⟩ := scalar_copied s layout
  obtain ⟨bm, bp, bd, bPC⟩ := coordinate_copied a aLayout
  obtain ⟨pm, pp, pd, index, old, pPC⟩ := setup_points b
  unfold readyInput inputSetup
  rw [run_append, run_append]
  refine ⟨?_, pp.trans (bp.trans ap), pd.trans (bd.trans ad), index, old, ?_⟩
  · rw [pm, show b.reg 2 = _ from bp, show b.mem = _ from bm, show a.reg 2 = _ from ap,
      show a.reg 11 = _ from au, scalar_preserves_coordinate s layout, show a.mem = _ from am, initialStores,
      wordStores_append, wordStores_append]
    simp [pointStores, wordStores, storeWords, BitVec.add_assoc]
  · rw [pPC, show b.pc = _ from bPC, show a.pc = _ from aPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem initialized_block (sp : Addr) (m : Arm64.Memory) (k u w : Words) (off : Nat)
    (present : ∀ i : Fin 4, (off + 8 * i.val, wordAt w i) ∈ initialStores k u) :
    readWords (wordStores sp m (initialStores k u)) (sp + BitVec.ofNat 64 off) = w := by
  have word (i : Fin 4) : (wordStores sp m (initialStores k u)).read64
      (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val)) = wordAt w i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact initial_store_value sp m k u _ _ (present i)
  have lo := word 0
  have ml := word 1
  have mh := word 2
  have hi := word 3
  simp only [readWords, Fin.val_zero, fin1, fin2, fin3, Nat.reduceMul,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero, wordAt] at lo ml mh hi ⊢
  rw [lo, ml, mh, hi]

theorem inputs_frame (s : CPU) (layout : CopyLayout s) (p : Addr)
    (off : ¬(⟨s.reg 2, 512⟩ : Region).Contains p) :
    (readyInput s).mem.cells p = s.mem.cells p := by
  rw [(inputs_initialized s layout).1]
  apply wordStores_outside
  intro item inStores
  have set : item.1 ∈ (initialStores (readWords s.mem (s.reg 10)) (readWords s.mem (s.reg 11))).map Prod.fst :=
    List.mem_map_of_mem inStores
  rw [initial_store_offsets] at set
  have fit : item.1 + 8 ≤ 512 := (show ∀ j ∈ [0,8,16,24,32,128,40,136,48,144,56,152,160,168,176,184,64,72,80,88,96,104,112,120],
    j + 8 ≤ 512 by decide +kernel) _ set
  let localFrame : Region := ⟨s.reg 2, 512⟩
  let slot := regionSlice localFrame item.1 8
  apply caller_outside_delta slot (regionSlice_valid _ _ _ layout.localValid fit)
  exact fun h => off (regionSlice_inside localFrame item.1 8 layout.localValid fit p h)

end Crypto.X25519.Ladder.RISCV64
