import Proofs.Secp256k1PointAffine.RISCVFieldCalls
import Proofs.Secp256k1PointAffine.RISCVPowerBounds

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.P256.ModMul.RISCV64 (stackRegion savedStack leftRegion rightRegion constantRegion resultRegion
  Footprints CallGrants save_outside)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.RISCV64 (fieldRead)
open Crypto.P256.PointLoad (read_written_limbs read_limbs_on read_word_on)

open Crypto.Ed25519.ScalarMul.RISCV64 (reordered)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

attribute [local irreducible] entered performed reordered

def outputOperand : Operand → Prop
  | .outputX | .outputY | .decoded => True
  | _ => False

instance (op : Operand) : Decidable (outputOperand op) := by cases op <;> simp [outputOperand] <;> infer_instance

def slotRegion (s : CPU) (op : Operand) : Region := ⟨slotAddress s op, 32⟩
def callFrame (s : CPU) : Region := ⟨s.reg 2 - 32#64, 32⟩
def modulusRegion (s : CPU) : Region := ⟨s.reg 21, 40⟩
def value (s : CPU) (op : Operand) : Nat := (readLimbs s.mem (slotAddress s op)).value

private theorem product_is_output (i : ProductIndex) : outputOperand (product i).output :=
  (by decide +kernel : ∀ j : ProductIndex, outputOperand (product j).output) i

structure Registers (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  table : t.reg 21 = s.reg 21
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem Registers.address {s t : CPU} (h : Registers s t) (op : Operand) :
    slotAddress t op = slotAddress s op := by cases op <;> simp only [slotAddress, h.stack, h.input, h.output]

theorem Registers.slot {s t : CPU} (h : Registers s t) (op : Operand) :
    slotRegion t op = slotRegion s op := by unfold slotRegion; rw [h.address]

structure Resources (base : Addr) (s : CPU) : Prop where
  slotReads : ∀ op, Readable s.mem (slotRegion s op)
  slotWrites : ∀ op, outputOperand op → Writable s.mem (slotRegion s op)
  frameRead : Readable s.mem (callFrame s)
  frameWrite : Writable s.mem (callFrame s)
  tableRead : Readable s.mem (modulusRegion s)
  frameSeparate : ∀ op, (callFrame s).Disjoint (slotRegion s op)
  frameTable : (callFrame s).Disjoint (modulusRegion s)
  outputTable : ∀ op, outputOperand op → (slotRegion s op).Disjoint (modulusRegion s)
  modulus : (readLimbs s.mem (s.reg 21)).value = prime
  inverse : (s.mem.read64 (s.reg 21 + 32#64)).toNat = 0xd838091dd2253531
  images : Loaded (imagesAt base) s.mem
  exec : ∀ r : Image, CodeGrants ((imagesAt base).bytes r) ((imagesAt base).address r) s

structure ProductResult (base : Addr) (i : ProductIndex) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (callOffset i + 4)
  registers : Registers s t
  status : t.reg 10 = 0
  value : value t (product i).output = Crypto.P256.ModMul.referenceValue prime (value s (product i).left) (value s (product i).right)
  outside : ∀ p, ¬(callFrame s).Contains p → ¬(slotRegion s (product i).output).Contains p →
    t.mem.cells p = s.mem.cells p

private theorem link_alignment {base : Addr} {s : CPU} (r : Resources base s) (i : ProductIndex) :
    (base + BitVec.ofNat 64 (callOffset i + 4)).toNat % 2 = 0 := by
  have halign := (r.exec .wrapper).align
  have off : (BitVec.ofNat 64 (callOffset i + 4)).toNat % 2 = 0 :=
    (by decide +kernel : ∀ j : ProductIndex, (BitVec.ofNat 64 (callOffset j + 4)).toNat % 2 = 0) i
  rw [BitVec.toNat_add]
  change base.toNat % 2 = 0 at halign
  omega

theorem execute_product {base : Addr} {s : CPU} (i : ProductIndex)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (r : Resources base s)
    (leftReduced : value s (product i).left < prime) (rightReduced : value s (product i).right < prime) :
    Replay (imagesAt base) s (productEvents i s) (performed i s) ∧ ProductResult base i s (performed i s) := by
  let t := reordered (entered i s)
  have e : Normalized base i s t := (entered_effect base i s pc).normalized
  have frame : stackRegion t = callFrame s := by unfold stackRegion savedStack callFrame; rw [e.stack]
  have dest : resultRegion t = slotRegion s (product i).output := by unfold resultRegion slotRegion; rw [e.output]
  have lhs : leftRegion t = slotRegion s (product i).left := by unfold leftRegion slotRegion; rw [e.lhs]
  have rhs : rightRegion t = slotRegion s (product i).right := by unfold rightRegion slotRegion; rw [e.rhs]
  have pool : constantRegion t = modulusRegion s := by unfold constantRegion modulusRegion; rw [e.modulus]
  have scratchRead : Readable t.mem (stackRegion t) := by rw [frame, e.memory]; exact r.frameRead
  have scratchWrite : Writable t.mem (stackRegion t) := by rw [frame, e.memory]; exact r.frameWrite
  have leftRead : Readable t.mem (leftRegion t) := by rw [lhs, e.memory]; exact r.slotReads _
  have rightRead : Readable t.mem (rightRegion t) := by rw [rhs, e.memory]; exact r.slotReads _
  have outputWrite : Writable t.mem (resultRegion t) := by rw [dest, e.memory]; exact r.slotWrites _ (product_is_output i)
  have tableRead : Readable t.mem (constantRegion t) := by rw [pool, e.memory]; exact r.tableRead
  have footprint : Footprints t :=
    ⟨scratchRead.extent, outputWrite.extent, leftRead.extent, rightRead.extent, tableRead.extent,
      frame.symm ▸ dest.symm ▸ r.frameSeparate _, frame.symm ▸ lhs.symm ▸ r.frameSeparate _,
      frame.symm ▸ rhs.symm ▸ r.frameSeparate _, frame.symm ▸ pool.symm ▸ r.frameTable⟩
  have rights : CallGrants t :=
    ⟨leftRead.window, rightRead.window, tableRead.window, outputWrite.window, scratchRead.window, scratchWrite.window⟩
  have modulus : (fieldRead t 13).value = prime := by rw [fieldRead, e.memory, e.modulus]; exact r.modulus
  have inverse : (t.mem.read64 (t.reg 13 + 32#64)).toNat = 0xd838091dd2253531 := by rw [e.memory, e.modulus]; exact r.inverse
  have left : (fieldRead t 11).value = value s (product i).left := by rw [fieldRead, e.memory, e.lhs]; rfl
  have right : (fieldRead t 12).value = value s (product i).right := by rw [fieldRead, e.memory, e.rhs]; rfl
  have modulo : Crypto.P256.ModMul.Modulus (fieldRead t 13).value (t.mem.read64 (t.reg 13 + 32#64)).toNat := by
    rw [modulus, inverse]
    constructor <;> decide +kernel
  have input : Crypto.P256.PointLoad.RISCV64.Operands .mul t :=
    ⟨left.symm ▸ modulus.symm ▸ leftReduced, right.symm ▸ modulus.symm ▸ rightReduced,
      e.link.symm ▸ link_alignment r i, fun _ => ⟨footprint, modulo⟩⟩
  obtain ⟨words, run, effect, ret⟩ := linked_field_call i pc r.images (r.exec .wrapper) (r.exec (.leaf .multiply)) rights input
  have saved : Registers s (performed i s) :=
    ⟨effect.stack.trans e.stack, effect.input.trans e.parentInput, effect.output.trans e.parentOutput,
      effect.pool.trans e.parentModulus,
      effect.r22.trans e.r22,
      effect.r23.trans e.r23,
      effect.r24.trans e.r24,
      effect.r25.trans e.r25,
      effect.r26.trans e.r26,
      effect.r27.trans e.r27⟩
  refine ⟨run, ret, saved, effect.status, ?_, ?_⟩
  · unfold value
    rw [saved.address, effect.memory, e.output]
    have written : readLimbs (writeLimbs (Crypto.P256.ModMul.RISCV64.savedMemory t)
        (slotAddress s (product i).output) words) (slotAddress s (product i).output) = words :=
      read_written_limbs _ _ _
    change (readLimbs (writeLimbs (Crypto.P256.ModMul.RISCV64.savedMemory t) _ words) _).value = _
    rw [written, effect.value]
    change Crypto.P256.ModMul.referenceValue (fieldRead t 13).value (fieldRead t 11).value (fieldRead t 12).value = _
    rw [modulus, left, right]
    rfl
  · intro p outsideFrame outsideDest
    have destFar := caller_outside_delta _ (r.slotWrites _ (product_is_output i)).extent p outsideDest
    rw [effect.memory, e.output]
    have wrote := writeWords_outside (Crypto.P256.ModMul.RISCV64.savedMemory t)
      (slotAddress s (product i).output) (Crypto.P256.ModAdd.RISCV64.wordAt words) 4 p destFar
    exact wrote.trans ((save_outside t scratchRead.extent p (frame.symm ▸ outsideFrame)).trans (congrArg (fun m => m.cells p) e.memory))

theorem product_keeps {base : Addr} {i : ProductIndex} {s t : CPU}
    (h : ProductResult base i s t) (r : Resources base s) (op : Operand)
    (apart : (slotRegion s (product i).output).Disjoint (slotRegion s op)) :
    value t op = value s op := by
  unfold value
  rw [h.registers.address]
  have same (p : Addr) (hit : (slotRegion s op).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside p (fun stack => r.frameSeparate op p ⟨stack, hit⟩) (fun dst => apart p ⟨dst, hit⟩)
  have equal := read_limbs_on (r.slotReads op).extent same 0 (by change 0 + 32 ≤ 32; decide)
  exact congrArg _ (by simpa [slotRegion] using equal)

theorem next_resources {base : Addr} {i : ProductIndex} {s t : CPU}
    (r : Resources base s) (run : Replay (imagesAt base) s (productEvents i s) t)
    (h : ProductResult base i s t) : Resources base t := by
  have stack : callFrame t = callFrame s := by unfold callFrame; rw [h.registers.stack]
  have table : modulusRegion t = modulusRegion s := by unfold modulusRegion; rw [h.registers.table]
  have same (p : Addr) (hit : (modulusRegion s).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside p (fun inFrame => r.frameTable _ ⟨inFrame, hit⟩)
      (fun inOut => r.outputTable _ (product_is_output i) _ ⟨inOut, hit⟩)
  refine ⟨fun op => (h.registers.slot op).symm ▸ retain_read run (r.slotReads op),
    fun op dst => (h.registers.slot op).symm ▸ retain_write run (r.slotWrites op dst),
    stack.symm ▸ retain_read run r.frameRead, stack.symm ▸ retain_write run r.frameWrite,
    table.symm ▸ retain_read run r.tableRead,
    fun op => stack.symm ▸ (h.registers.slot op).symm ▸ r.frameSeparate op,
    stack.symm ▸ table.symm ▸ r.frameTable,
    fun op dst => (h.registers.slot op).symm ▸ table.symm ▸ r.outputTable op dst, ?_, ?_,
    run.keeps_code r.images, fun rgn => run.keeps_exec (r.exec rgn)⟩
  · rw [h.registers.table, ← r.modulus]
    have x := read_limbs_on r.tableRead.extent same 0 (by change 0 + 32 ≤ 40; decide)
    exact congrArg _ (by simpa [modulusRegion] using x)
  · rw [h.registers.table, ← r.inverse]
    exact congrArg BitVec.toNat (read_word_on r.tableRead.extent same 32 (by change 32 + 8 ≤ 40; decide))

theorem execute_ready_product {base : Addr} {i : ProductIndex} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (r : Resources base s)
    (lhs : value s (product i).left < prime) (rhs : value s (product i).right < prime) :
    Replay (imagesAt base) s (productEvents i s) (performed i s) ∧
      ProductResult base i s (performed i s) ∧ Resources base (performed i s) := by
  obtain ⟨run, result⟩ := execute_product i pc r lhs rhs
  exact ⟨run, result, next_resources r run result⟩

end Crypto.Secp256k1.PointAffine.RISCV64
